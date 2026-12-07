package com.pickle.breakingnews

import android.app.Activity
import android.app.Notification
import android.app.NotificationChannel
import android.app.NotificationManager
import android.app.PendingIntent
import android.content.ContentValues
import android.content.Context
import android.content.Intent
import android.content.pm.PackageManager
import android.database.sqlite.SQLiteDatabase
import android.database.sqlite.SQLiteOpenHelper
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.webkit.WebResourceRequest
import android.webkit.WebResourceResponse
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import org.json.JSONArray
import org.json.JSONObject
import org.xmlpull.v1.XmlPullParser
import org.xmlpull.v1.XmlPullParserFactory
import java.io.ByteArrayInputStream
import java.io.StringReader
import java.net.HttpURLConnection
import java.net.URL
import java.net.URLEncoder
import java.text.SimpleDateFormat
import java.util.Locale
import java.util.TimeZone
import java.util.concurrent.Callable
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.Executors
import java.util.concurrent.ScheduledExecutorService
import java.util.concurrent.ScheduledFuture
import java.util.concurrent.TimeUnit

class MainActivity : Activity() {
    private lateinit var webView: WebView
    private lateinit var learnDb: LearnDbHelper
    private val pool = Executors.newFixedThreadPool(14)
    private val bgScheduler: ScheduledExecutorService = Executors.newSingleThreadScheduledExecutor()
    private var bgTask: ScheduledFuture<*>? = null
    @Volatile private var lastSnapshotSaveTs = 0L
    private val transCache = ConcurrentHashMap<String, String>()
    private val feedCache = ConcurrentHashMap<String, Pair<Long, JSONArray>>()
    private val idxCache = ConcurrentHashMap<String, Pair<Long, JSONArray>>()
    private val learnedWeights = ConcurrentHashMap<String, Pair<Double, Int>>()
    private val botSeenLinks = ConcurrentHashMap.newKeySet<String>()
    private val botPrevSectorScores = ConcurrentHashMap<String, Int>()
    private val botEvolvedLinks = ConcurrentHashMap.newKeySet<String>()
    @Volatile private var botNotifyEnabled = true
    @Volatile private var botEvolveCount = 0

    private class LearnDbHelper(ctx: Context) : SQLiteOpenHelper(ctx, "wire_learn.db", null, 3) {
        override fun onCreate(db: SQLiteDatabase) {
            db.execSQL("CREATE TABLE IF NOT EXISTS learned_weights (phrase TEXT PRIMARY KEY, weight REAL NOT NULL, hits INTEGER NOT NULL, updated_at INTEGER NOT NULL)")
            db.execSQL("CREATE TABLE IF NOT EXISTS sector_snapshots (id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER NOT NULL, sector TEXT NOT NULL, score INTEGER NOT NULL, total INTEGER NOT NULL)")
            db.execSQL("CREATE INDEX IF NOT EXISTS idx_sec_snap_ts ON sector_snapshots(sector, ts)")
            db.execSQL("CREATE TABLE IF NOT EXISTS bot_logs (id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER NOT NULL, kind TEXT NOT NULL, sector TEXT NOT NULL, title TEXT NOT NULL, detail TEXT NOT NULL)")
        }
        override fun onUpgrade(db: SQLiteDatabase, oldV: Int, newV: Int) {
            if (oldV < 2) {
                db.execSQL("CREATE TABLE IF NOT EXISTS sector_snapshots (id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER NOT NULL, sector TEXT NOT NULL, score INTEGER NOT NULL, total INTEGER NOT NULL)")
                db.execSQL("CREATE INDEX IF NOT EXISTS idx_sec_snap_ts ON sector_snapshots(sector, ts)")
            }
            if (oldV < 3) {
                db.execSQL("CREATE TABLE IF NOT EXISTS bot_logs (id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER NOT NULL, kind TEXT NOT NULL, sector TEXT NOT NULL, title TEXT NOT NULL, detail TEXT NOT NULL)")
            }
        }
    }

    private fun recordSectorSnapshots(secList: List<JSONObject>) {
        val now = System.currentTimeMillis() / 1000L
        if (now - lastSnapshotSaveTs < 60) return
        lastSnapshotSaveTs = now
        try {
            val db = learnDb.writableDatabase
            db.beginTransaction()
            try {
                for (s in secList) {
                    val cv = ContentValues().apply {
                        put("ts", now)
                        put("sector", s.optString("sector"))
                        put("score", s.optInt("score", 0))
                        put("total", s.optInt("total", 0))
                    }
                    db.insert("sector_snapshots", null, cv)
                }
                db.delete("sector_snapshots", "ts < ?", arrayOf((now - 172800L).toString()))
                db.setTransactionSuccessful()
            } finally {
                db.endTransaction()
            }
        } catch (_: Exception) {}
    }

    private fun getSectorMomentum(sector: String, curScore: Int, curTotal: Int): Triple<Int, Int, JSONArray> {
        val now = System.currentTimeMillis() / 1000L
        val spark = JSONArray()
        var baseScore = curScore
        var baseTotal = curTotal
        try {
            val db = learnDb.readableDatabase
            val pts = mutableListOf<Int>()
            db.rawQuery(
                "SELECT ts, score, total FROM sector_snapshots WHERE sector = ? AND ts >= ? ORDER BY ts ASC",
                arrayOf(sector, (now - 3600L).toString())
            ).use { c ->
                while (c.moveToNext()) {
                    val sc = c.getInt(1)
                    val tot = c.getInt(2)
                    if (pts.isEmpty()) {
                        baseScore = sc
                        baseTotal = tot
                    }
                    pts.add(sc)
                }
            }
            val step = maxOf(1, pts.size / 10)
            for (i in pts.indices step step) spark.put(pts[i])
            if (pts.isNotEmpty()) spark.put(curScore)
        } catch (_: Exception) {}
        return Triple(curScore - baseScore, maxOf(0, curTotal - baseTotal), spark)
    }

    private fun loadLearnedFromDb() {
        learnedWeights.clear()
        val db = learnDb.readableDatabase
        db.rawQuery("SELECT phrase, weight, hits FROM learned_weights ORDER BY ABS(weight) DESC, hits DESC", null).use { c ->
            while (c.moveToNext()) {
                learnedWeights[c.getString(0)] = c.getDouble(1) to c.getInt(2)
            }
        }
    }

    private val learnStopwords = setOf("속보", "오늘", "내일", "어제", "기자", "특징주", "관련", "위해", "대한", "통해", "따라", "에서", "으로", "까지", "부터", "한다", "했다", "있는", "없는", "된다", "됐다", "뉴스", "단독", "종합")

    private fun extractPhrases(title: String): List<Pair<String, Double>> {
        val cleaned = title.lowercase(Locale.ROOT)
            .replace(Regex("[^a-z0-9가-힣\\s]"), " ")
            .trim()
        val tokens = cleaned.split(Regex("\\s+")).filter { it.length >= 2 && !learnStopwords.contains(it) }
        val out = mutableListOf<Pair<String, Double>>()
        for (t in tokens) out.add(t to 1.0)
        for (i in 0 until tokens.size - 1) {
            out.add("${tokens[i]} ${tokens[i + 1]}" to 2.0)
        }
        return out.distinctBy { it.first }
    }

    private fun handleLearn(title: String, target: Int): JSONObject {
        val phrases = extractPhrases(title)
        val db = learnDb.writableDatabase
        val now = System.currentTimeMillis() / 1000L
        val dir = when {
            target > 0 -> 1.0
            target < 0 -> -1.0
            else -> 0.0
        }
        val learnedList = JSONArray()
        for ((phrase, mult) in phrases) {
            val cur = learnedWeights[phrase]
            val oldW = cur?.first ?: 0.0
            val oldHits = cur?.second ?: 0
            val newW = if (dir == 0.0) {
                oldW * 0.4
            } else {
                (oldW + dir * 0.75 * mult).coerceIn(-4.5, 4.5)
            }
            val cv = ContentValues().apply {
                put("phrase", phrase)
                put("weight", newW)
                put("hits", oldHits + 1)
                put("updated_at", now)
            }
            db.insertWithOnConflict("learned_weights", null, cv, SQLiteDatabase.CONFLICT_REPLACE)
            learnedWeights[phrase] = newW to (oldHits + 1)
            if (mult >= 1.5 || kotlin.math.abs(newW) >= 0.7) {
                learnedList.put(phrase)
            }
        }
        feedCache.clear()
        val (_, newSc, newReason) = classifyAndScore(title, "")
        return JSONObject()
            .put("ok", true)
            .put("score", newSc)
            .put("reason", newReason)
            .put("learned_count", learnedWeights.size)
            .put("phrases", learnedList)
    }

    private fun handleLearnedList(): JSONObject {
        val arr = JSONArray()
        val entries = learnedWeights.entries.sortedWith(
            compareByDescending<Map.Entry<String, Pair<Double, Int>>> { kotlin.math.abs(it.value.first) }
                .thenByDescending { it.value.second }
        )
        for ((p, v) in entries.take(80)) {
            arr.put(
                JSONObject()
                    .put("phrase", p)
                    .put("weight", kotlin.math.round(v.first * 100.0) / 100.0)
                    .put("hits", v.second)
            )
        }
        return JSONObject().put("ok", true).put("items", arr)
    }

    private fun handleLearnedDelete(phrase: String): JSONObject {
        val db = learnDb.writableDatabase
        db.delete("learned_weights", "phrase = ?", arrayOf(phrase))
        learnedWeights.remove(phrase)
        feedCache.clear()
        return JSONObject().put("ok", true)
    }

    private fun handleLearnedReset(): JSONObject {
        val db = learnDb.writableDatabase
        db.delete("learned_weights", null, null)
        learnedWeights.clear()
        feedCache.clear()
        return JSONObject().put("ok", true)
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        learnDb = LearnDbHelper(this)
        loadLearnedFromDb()
        val prefs = getSharedPreferences("wire_bot_prefs", Context.MODE_PRIVATE)
        botNotifyEnabled = prefs.getBoolean("notify_enabled", true)
        botEvolveCount = prefs.getInt("evolve_count", 0)
        ensureNotificationChannel()
        if (Build.VERSION.SDK_INT >= 33 && checkSelfPermission(android.Manifest.permission.POST_NOTIFICATIONS) != PackageManager.PERMISSION_GRANTED) {
            requestPermissions(arrayOf(android.Manifest.permission.POST_NOTIFICATIONS), 101)
        }
        webView = WebView(this)
        setContentView(webView)

        val ws = webView.settings
        ws.javaScriptEnabled = true
        ws.domStorageEnabled = true
        ws.databaseEnabled = true
        ws.cacheMode = WebSettings.LOAD_DEFAULT

        webView.webViewClient = object : WebViewClient() {
            override fun shouldOverrideUrlLoading(view: WebView?, request: WebResourceRequest?): Boolean {
                val u = request?.url ?: return false
                if (u.host == "local.wire") return false
                try {
                    startActivity(Intent(Intent.ACTION_VIEW, u))
                } catch (_: Exception) {}
                return true
            }

            override fun shouldInterceptRequest(view: WebView?, request: WebResourceRequest?): WebResourceResponse? {
                val u = request?.url ?: return null
                if (u.host != "local.wire") return null
                val path = u.path ?: "/"

                return try {
                    when {
                        path == "/" || path == "/index.html" -> {
                            val bytes = assets.open("index.html").readBytes()
                            WebResourceResponse("text/html", "UTF-8", ByteArrayInputStream(bytes))
                        }
                        path == "/api/load" -> jsonResp(handleLoad())
                        path == "/api/news" -> {
                            val tab = u.getQueryParameter("tab") ?: "all"
                            val q = u.getQueryParameter("q") ?: ""
                            val force = u.getQueryParameter("force") == "1"
                            jsonResp(handleNews(tab, q, force))
                        }
                        path == "/api/sentiment" -> {
                            val force = u.getQueryParameter("force") == "1"
                            jsonResp(handleSentiment(force))
                        }
                        path == "/api/chart" -> {
                            val sym = u.getQueryParameter("symbol") ?: "^KS11"
                            val tf = u.getQueryParameter("tf") ?: u.getQueryParameter("interval") ?: "1m"
                            jsonResp(handleChart(sym, tf))
                        }
                        path == "/api/learn" -> {
                            val title = u.getQueryParameter("title") ?: ""
                            val target = (u.getQueryParameter("target") ?: "0").toIntOrNull() ?: 0
                            jsonResp(handleLearn(title, target))
                        }
                        path == "/api/learned" -> jsonResp(handleLearnedList())
                        path == "/api/learned/delete" -> {
                            val phrase = u.getQueryParameter("phrase") ?: ""
                            jsonResp(handleLearnedDelete(phrase))
                        }
                        path == "/api/learned/reset" -> jsonResp(handleLearnedReset())
                        path == "/api/bot" -> jsonResp(handleBotStatus())
                        path == "/api/bot/notify" -> {
                            val en = (u.getQueryParameter("enabled") ?: "1") == "1"
                            jsonResp(handleBotNotifyToggle(en))
                        }
                        else -> null
                    }
                } catch (e: Exception) {
                    val err = JSONObject().put("ok", false).put("error", e.message ?: "error")
                    jsonResp(err)
                }
            }
        }

        webView.loadUrl("https://local.wire/index.html")
    }

    override fun onResume() {
        super.onResume()
        if (bgTask == null || bgTask?.isCancelled == true) {
            bgTask = bgScheduler.scheduleWithFixedDelay({
                try {
                    val kr = fetchKrTop(true)
                    val gl = fetchGlobalTop(true)
                    val idx = fetchMarketIndices(true)
                    runBotCycle(kr, gl, idx)
                } catch (_: Exception) {}
            }, 3, 3, TimeUnit.SECONDS)
        }
    }

    override fun onPause() {
        super.onPause()
        bgTask?.cancel(false)
        bgTask = null
    }

    override fun onDestroy() {
        super.onDestroy()
        bgTask?.cancel(false)
        bgScheduler.shutdownNow()
    }

    @Deprecated("Deprecated in Java")
    override fun onBackPressed() {
        if (this::webView.isInitialized && webView.canGoBack()) {
            webView.goBack()
        } else {
            super.onBackPressed()
        }
    }

    private fun jsonResp(obj: JSONObject): WebResourceResponse {
        val headers = HashMap<String, String>()
        headers["Access-Control-Allow-Origin"] = "*"
        headers["Cache-Control"] = "no-store"
        return WebResourceResponse(
            "application/json",
            "UTF-8",
            200,
            "OK",
            headers,
            ByteArrayInputStream(obj.toString().toByteArray(Charsets.UTF_8))
        )
    }

    private fun httpGet(urlStr: String, timeoutMs: Int = 5500): String {
        val conn = (URL(urlStr).openConnection() as HttpURLConnection)
        conn.requestMethod = "GET"
        conn.connectTimeout = timeoutMs
        conn.readTimeout = timeoutMs
        conn.setRequestProperty("User-Agent", "Mozilla/5.0 (Linux; Android 14) AppleWebKit/537.36 Chrome/120.0 Mobile Safari/537.36")
        return conn.inputStream.bufferedReader(Charsets.UTF_8).use { it.readText() }
    }

    private fun hasHangul(s: String): Boolean {
        for (ch in s) {
            if (ch in '\uAC00'..'\uD7A3') return true
        }
        return false
    }

    private fun translateToKo(text: String): String {
        if (text.isBlank() || hasHangul(text)) return text
        transCache[text]?.let { return it }
        return try {
            val q = URLEncoder.encode(text, "UTF-8")
            val body = httpGet("https://translate.googleapis.com/translate_a/single?client=gtx&sl=auto&tl=ko&dt=t&q=$q", 3000)
            val arr = JSONArray(body).getJSONArray(0)
            val sb = StringBuilder()
            for (i in 0 until arr.length()) {
                sb.append(arr.getJSONArray(i).getString(0))
            }
            val res = sb.toString().trim().ifEmpty { text }
            transCache[text] = res
            res
        } catch (_: Exception) {
            text
        }
    }

    private fun parsePubDate(raw: String): Long {
        if (raw.isBlank()) return 0L
        val normalized = raw.trim()
            .replace(Regex("^([A-Za-z]{3}),(\\d)"), "$1, $2")
            .replace(Regex("([+-]\\d{2}):(\\d{2})$"), "$1$2")
        val fmts = listOf(
            "EEE, dd MMM yyyy HH:mm:ss Z",
            "EEE, d MMM yyyy HH:mm:ss Z",
            "EEE, dd MMM yyyy HH:mm:ss z",
            "EEE, d MMM yyyy HH:mm:ss z",
            "yyyy-MM-dd'T'HH:mm:ss'Z'",
            "yyyy-MM-dd'T'HH:mm:ssZ",
            "yyyy-MM-dd HH:mm:ss Z",
            "yyyy-MM-dd HH:mm:ss"
        )
        for (f in fmts) {
            try {
                val sdf = SimpleDateFormat(f, Locale.US)
                sdf.timeZone = TimeZone.getTimeZone(if (f == "yyyy-MM-dd HH:mm:ss") "Asia/Seoul" else "UTC")
                val d = sdf.parse(normalized)
                if (d != null) return d.time / 1000L
            } catch (_: Exception) {}
        }
        return 0L
    }

    private val sectorRules = listOf(
        "반도체·AI" to listOf("반도체", "삼성전자", "sk하이닉스", "하이닉스", "엔비디아", "tsmc", "asml", "arm", "amd", "인텔", "브로드컴", "마벨", "마이크론", "키옥시아", "퀄컴", "미디어텍", "hbm", "hbm3e", "hbm4", "hbm4e", "cxl", "pim", "npu", "gpu", "tpu", "asic", "온디바이스ai", "엣지ai", "ai칩", "ai가속기", "ai서버", "데이터센터", "하이퍼스케일러", "cowos", "유리기판", "글라스기판", "tgv", "fcbga", "어드밴스드패키징", "2.5d패키징", "3d패키징", "파운드리", "2나노", "3나노", "4나노", "gaa", "핀펫", "euv", "high-na", "노광장비", "웨이퍼", "디램", "d램", "ddr5", "lpddr5", "gddr7", "낸드", "낸드플래시", "essd", "기업용ssd", "메모리", "레거시반도체", "시스템반도체", "팹리스", "디자인하우스", "eda", "반도체ip", "칩렛", "인터포저", "실리콘관통전극", "tsv", "tc본더", "하이브리드본딩", "한미반도체", "이수페타시스", "리노공업", "hpsp", "주성엔지니어링", "테크윙", "피에스케이", "isc", "원익ips", "유진테크", "솔브레인", "동진쎄미켐", "하나마이크론", "두산테스나", "가온칩스", "에이직랜드", "오픈엣지테크놀로지", "파두", "필옵틱스", "와이씨켐", "켐트로닉스", "한솔케미칼", "미코", "티씨케이", "월덱스", "코미코", "에스앤에스텍", "에프에스티", "포토레지스트", "불화수소", "블랭크마스크", "펠리클", "증착", "식각", "세정", "cmp", "슬러리", "전구체", "테스트소켓", "프로브카드", "번인테스터", "웨이퍼테스트", "어닐링", "고압수소어닐링", "전력반도체", "sic", "gan", "질화갈륨", "탄화규소", "실리콘카바이드", "모스펫", "igbt", "mcu", "cis", "이미지센서", "ddi", "pmic", "전력관리칩", "생성형ai", "llm", "거대언어모델", "멀티모달", "추론모델", "ai에이전트", "소버린ai", "피지컬ai", "딥시크", "오픈ai", "앤트로픽", "퍼플렉시티", "코파일럿", "제미나이", "클로드", "라마", "랙스케일", "액침냉각", "수랭식", "cdu", "열관리", "코워스"),
        "2차전지·전력" to listOf("2차전지", "배터리", "lg에너지솔루션", "lg엔솔", "삼성sdi", "sk온", "에코프로", "에코프로비엠", "에코프로머티", "포스코퓨처엠", "엘앤에프", "코스모신소재", "엔켐", "동화기업", "천보", "솔루스첨단소재", "롯데에너지머티리얼즈", "sk아이이테크놀로지", "더블유씨피", "피엔티", "윤성에프앤씨", "하나기술", "필에너지", "이녹스", "대주전자재료", "나노신소재", "전고체배터리", "전고체전해질", "황화물계", "산화물계", "lfp", "리튬인산철", "lmfp", "미드니켈", "하이니켈", "ncm", "nca", "4680", "원통형배터리", "각형배터리", "파우치형", "양극재", "음극재", "실리콘음극재", "분리막", "전해액", "전해질", "리튬염", "동박", "알루미늄박", "도전재", "탄소나노튜브", "cnt", "바인더", "건식전극", "건식공정", "셀투팩", "ctp", "bms", "배터리관리시스템", "폐배터리", "리사이클링", "성일하이텍", "새빗켐", "전기차", "ev", "하이브리드", "hev", "phev", "캐즘", "보조금", "ira", "feoc", "ess", "에너지저장장치", "전력기기", "전력설비", "변압기", "초고압변압기", "배전변압기", "주상변압기", "hd현대일렉트릭", "효성중공업", "ls일렉트릭", "제룡전기", "일진전기", "산일전기", "대한전선", "ls전선", "가온전선", "ls에코에너지", "hvdc", "초고압직류송전", "송배전", "전력망", "스마트그리드", "vpp", "가상발전소", "원전", "원자력", "smr", "소형모듈원전", "두산에너빌리티", "한전기술", "한전kps", "현대건설", "우진", "비에이치아이", "우리기술", "서전기전", "보성파워텍", "체코원전", "폴란드원전", "루마니아원전", "신한울", "원전해체", "사용후핵연료", "태양광", "풍력", "해상풍력", "수소", "청정수소", "액화수소", "암모니아", "탄소포집", "ccus"),
        "빅테크·로봇" to listOf("빅테크", "애플", "마이크로소프트", "구글", "알파벳", "아마존", "메타", "테슬라", "넷플릭스", "팔란티어", "오라클", "세일즈포스", "서비스나우", "스노우플레이크", "어도비", "우버", "에어비앤비", "쇼피파이", "naver", "네이버", "카카오", "크래프톤", "엔씨소프트", "펄어비스", "시프트업", "하이브", "에스엠", "jyp엔터", "와이지엔터", "k팝", "음원", "콘서트", "스튜디오드래곤", "cj enm", "soop", "디즈니", "로봇", "휴머노이드", "옵티머스", "피규어ai", "보스턴다이내믹스", "레인보우로보틱스", "두산로보틱스", "뉴로메카", "티로보틱스", "유일로보틱스", "엔젤로보틱스", "에스피지", "에스비비테크", "로보티즈", "감속기", "하모닉드라이브", "액추에이터", "서보모터", "협동로봇", "물류로봇", "의료로봇", "수술로봇", "자율주행", "fsd", "로보택시", "웨이모", "라이다", "레이다", "sdv", "소프트웨어중심차", "현대차", "기아", "현대모비스", "현대오토에버", "만도", "hl만도", "에스오에스랩", "퓨런티어", "라닉스", "양자컴퓨터", "양자컴퓨팅", "큐비트", "아이온큐", "리게티", "디웨이브", "퀀텀", "양자암호", "양자통신", "초전도체", "ar", "vr", "xr", "메타버스", "스마트글래스", "비전프로", "아이폰", "갤럭시", "폴더블", "클라우드", "aws", "애저", "구글클라우드", "saas", "전자상거래", "이커머스", "쿠팡", "알리", "테무", "웹툰", "ott", "k콘텐츠"),
        "방산·조선·우주" to listOf("방산", "k방산", "한화에어로스페이스", "한화에어로", "현대로템", "lig넥스원", "한국항공우주", "kai", "한화시스템", "풍산", "snt다이내믹스", "엠앤씨솔루션", "삼양컴텍", "k2전차", "k9자주포", "천무", "천궁", "천궁2", "l-sam", "패트리어트", "비궁", "kf-21", "fa-50", "수리온", "아파치", "무인기", "스텔스", "드론", "안티드론", "자폭드론", "방산수출", "폴란드방산", "루마니아방산", "중동방산", "사우디방산", "나토", "국방예산", "군비증강", "탄약", "포탄", "미사일", "요격미사일", "방공망", "레이더", "aesa레이더", "전자전", "조선", "hd한국조선해양", "hd현대중공업", "hd현대미포", "한화오션", "삼성중공업", "stx엔진", "한화엔진", "hd현대마린솔루션", "한국카본", "동성화인텍", "세진중공업", "lng선", "lng운반선", "vlcc", "초대형원유운반선", "컨테이너선", "암모니아선", "메탄올선", "쇄빙선", "특수선", "잠수함", "이지스함", "구축함", "호위함", "해군mro", "미해군mro", "함정mro", "선가", "클락슨", "수주잔고", "우주", "스페이스x", "스타링크", "로켓랩", "블루오리진", "아르테미스", "달탐사", "화성탐사", "누리호", "재사용발사체", "저궤도위성", "위성통신", "초소형위성", "쎄트렉아이", "ap위성", "컨텍", "이노스페이스", "루미르", "uam", "도심항공교통", "evtol", "에어택시", "해운"),
        "바이오·헬스" to listOf("바이오", "제약", "신약", "삼성바이오로직스", "셀트리온", "알테오젠", "유한양행", "한미약품", "리가켐바이오", "에이비엘바이오", "펩트론", "삼천당제약", "보로노이", "오스코텍", "hlb", "녹십자", "대웅제약", "종근당", "sk바이오팜", "sk바이오사이언스", "루닛", "뷰노", "제이엘케이", "파마리서치", "클래시스", "휴젤", "메디톡스", "대웅", "덴티움", "오스템임플란트", "glp-1", "비만치료제", "위고비", "마운자로", "젭바운드", "오젬픽", "노보노디스크", "일라이릴리", "경구용비만약", "adc", "항체약물접합체", "이중항체", "삼중항체", "car-t", "세포유전자치료제", "유전자가위", "크리스퍼", "mrna", "rna치료제", "엑소좀", "마이크로바이옴", "면역항암제", "표적항암제", "키트루다", "렉라자", "임상1상", "임상2상", "임상3상", "가교임상", "전임상", "fda승인", "fda허가", "품목허가", "식약처", "ema", "nda", "bla", "ind", "패스트트랙", "혁신치료제", "기술이전", "기술수출", "라이선스아웃", "마일스톤", "로열티", "cdmo", "위탁생산", "바이오시밀러", "sc제형", "피하주사", "히알루로니다제", "치매치료제", "알츠하이머", "파킨슨", "당뇨", "대사이상지방간염", "mash", "아토피", "자가면역", "탈모치료제", "보톡스", "톡신", "필러", "스킨부스터", "미용의료기기", "의료ai", "진단키트", "원격의료", "디지털치료제", "임플란트"),
        "금융·코인" to listOf("금융", "은행", "증권", "보험", "kb금융", "신한지주", "하나금융지주", "우리금융지주", "메리츠금융지주", "기업은행", "카카오뱅크", "토스뱅크", "케이뱅크", "미래에셋증권", "키움증권", "삼성증권", "한국금융지주", "nh투자증권", "삼성화재", "db손해보험", "밸류업", "기업가치제고", "pbr", "저pbr", "roe", "자사주매입", "자사주소각", "배당", "고배당", "분기배당", "감액배당", "배당락", "주주환원", "행동주의펀드", "스튜어드십코드", "지배구조", "상법개정", "금투세", "배당소득분리과세", "공매도", "숏커버링", "숏스퀴즈", "신용융자", "반대매매", "증시안정펀드", "ipo", "공모주", "유상증자", "무상증자", "전환사채", "신주인수권부사채", "블록딜", "지분매각", "인수합병", "공개매수", "경영권분쟁", "상장폐지", "관리종목", "리츠", "맥쿼리인프라", "비트코인", "이더리움", "솔라나", "리플", "도지코인", "테더", "usdc", "스테이블코인", "가상자산", "암호화폐", "업비트", "빗썸", "코인베이스", "마이크로스트래티지", "mstr", "현물etf", "비트코인etf", "이더리움etf", "반감기", "디파이", "defi", "rwa", "실물연계자산", "토큰증권", "sto", "nft", "웹3", "블록체인", "cbdc", "디지털화폐", "김치프리미엄", "온체인", "우리기술투자", "한화투자증권", "갤럭시아머니트리", "다날", "핀테크", "간편결제", "애플페이", "부동산pf"),
        "거시·금리·환율" to listOf("금리", "기준금리", "금리인하", "금리인상", "금리동결", "빅컷", "베이비스텝", "자이언트스텝", "연준", "fed", "fomc", "파월", "한은", "한국은행", "금통위", "ecb", "boj", "일본은행", "피벗", "긴축", "양적완화", "qe", "양적긴축", "qt", "점도표", "베이지북", "잭슨홀", "물가", "인플레이션", "디스인플레이션", "스태그플레이션", "cpi", "소비자물가", "근원cpi", "pce", "개인소비지출", "ppi", "생산자물가", "기대인플레이션", "고용지표", "비농업고용", "실업률", "실업수당", "임금상승률", "구인이직", "jolts", "gdp", "경제성장률", "경기침체", "리세션", "연착륙", "노랜딩", "경착륙", "pmi", "제조업pmi", "서비스업pmi", "ism", "소매판매", "소비심리", "국채금리", "미10년물", "2년물", "장단기금리차", "국고채", "회사채", "크레딧스프레드", "환율", "원달러", "달러인덱스", "강달러", "약달러", "엔화", "엔캐리트레이드", "위안화", "유로화", "외환보유액", "환율개입", "무역수지", "경상수지", "수출지표", "관세", "보편관세", "상호관세", "트럼프관세", "미중갈등", "수출통제", "제재", "블랙리스트", "지정학", "중동위기", "휴전", "종전", "대선", "총선", "탄핵", "추경", "재정적자", "국가부채", "부채한도", "셧다운"),
        "원자재·에너지" to listOf("원자재", "국제유가", "wti", "브렌트유", "두바이유", "석유", "원유", "opec", "opec+", "감산", "증산", "셰일오일", "정제마진", "s-oil", "gs", "sk이노베이션", "흥구석유", "중앙에너비스", "한국석유", "천연가스", "lng", "셰일가스", "가스공사", "도시가스", "대왕고래", "동해가스전", "금값", "금시세", "골드바", "금etf", "은값", "구리", "닥터코퍼", "ls", "고려아연", "영풍", "알루미늄", "니켈", "리튬", "탄산리튬", "수산화리튬", "코발트", "망간", "아연", "철광석", "포스코", "현대제철", "세아베스틸", "희토류", "유니온", "유니온머티리얼", "동국알앤에스", "티플랙스", "흑연", "갈륨", "게르마늄", "안티모니", "요소수", "비료", "곡물", "밀", "옥수수", "대두", "팜유", "설탕", "커피", "코코아", "bdi", "발틱운임지수", "scfi", "상하이컨테이너운임", "해상운임", "홍해", "수에즈운하", "파나마운하", "호르무즈해협", "탄소배출권", "re100", "탄소국경세", "cbam", "석유화학", "나프타", "ncc", "에틸렌", "폴리실리콘", "oci", "한화솔루션", "씨에스윈드", "sk이터닉스"),
        "보안·사이버" to listOf("해킹", "사이버공격", "랜섬웨어", "악성코드", "디도스", "ddos", "피싱", "스미싱", "개인정보유출", "데이터유출", "계정탈취", "제로데이", "취약점", "보안패치", "정보보호", "사이버보안", "제로트러스트", "망분리", "클라우드보안", "ai보안", "딥페이크탐지", "안면인식", "생체인증", "패스키", "암호화", "양자내성암호", "pqc", "안랩", "지니언스", "샌즈랩", "파이오링크", "라온시큐어", "드림시큐리티", "시큐레터", "모니터랩", "윈스", "이글루", "수산아이앤티", "케이사인", "한싹", "크라우드스트라이크", "팔로알토", "지스케일러", "포티넷", "체크포인트", "센티넬원", "옥타", "클라우드플레어", "국정원", "kisa"),
        "소비·유통·건설" to listOf("k푸드", "라면수출", "삼양식품", "불닭볶음면", "농심", "오리온", "cj제일제당", "대상", "동원", "k뷰티", "화장품", "올리브영", "실리콘투", "에이피알", "아모레퍼시픽", "lg생활건강", "코스맥스", "한국콜마", "씨앤씨인터내셔널", "브이티", "면세점", "백화점", "편의점", "마트", "신세계", "이마트", "롯데쇼핑", "현대백화점", "bgf리테일", "gs리테일", "여행", "항공", "대한항공", "아시아나", "진에어", "제주항공", "티웨이항공", "하나투어", "모두투어", "카지노", "파라다이스", "gkl", "롯데관광개발", "호텔", "방한관광객", "유커", "건설", "재건축", "재개발", "분양", "미분양", "집값", "아파트", "전세", "주담대", "dsr", "ltv", "대우건설", "gs건설", "dl이앤씨", "hdc현대산업개발", "삼성물산", "현대엔지니어링", "시멘트", "모듈러주택", "네옴시티", "우크라이나재건", "전선", "통신", "sk텔레콤", "kt", "lg유플러스", "5g", "6g", "알뜰폰", "로밍", "택배", "물류", "cj대한통운", "한진")
    )

    private val posStrong = listOf("급등", "폭등", "사상 최대", "역대 최대", "호황", "돌파", "대박", "수주", "흑자", "승인", "통과", "랠리", "완전", "249%", "합병 성사", "합병 확정", "인수 확정", "인수 완료", "빅딜", "자사주 소각", "어닝 서프라이즈", "독점 공급", "surge", "soar", "record high", "rally", "beat", "approval")
    private val posMed = listOf("상승", "반등", "호재", "성장", "확대", "강세", "기대", "개선", "상향", "회복", "순매수", "협력", "제휴", "진정", "성공", "지원", "최고", "오르", "올라", "뛴", "넘어", "특허", "배당", "저평가", "밸류에이션 매력", "gain", "rise", "rebound", "upgrade", "growth")
    private val negStrong = listOf("폭락", "급락", "중단", "전면 중단", "전면중단", "취소", "파산", "쇼크", "붕괴", "초토화", "사망", "피해", "공격", "타격", "격추", "무산", "결렬", "백지화", "불발", "좌초", "파기", "철회", "포기", "유상증자", "상장폐지", "거래정지", "과징금", "리콜", "피크아웃", "잣대 마비", "plunge", "crash", "collapse", "bankrupt", "halt", "attack", "scrap", "called off", "terminated")
    private val negMed = listOf("하락", "약세", "악재", "우려", "위기", "해킹", "사이버 공격", "지연", "연기", "삭감", "적자", "감소", "부진", "경고", "관세", "제재", "수사", "조사", "반발", "순매도", "밀려", "후퇴", "위협", "불안", "냉각", "방해", "정지", "떨어", "내려", "난항", "제동", "차질", "갈등", "축소", "둔화", "적신호", "먹구름", "불투명", "벌금", "배상", "조정", "괴리", "고평가", "버블", "할인 압박", "논란", "숨고르기", "재고 부담", "차익 매물", "목표가 하향", "눈높이 하향", "가치평가 조정", "drop", "fall", "slump", "fear", "tariff", "sanction", "loss", "delay", "stall", "lawsuit", "correction", "bubble", "overvalued")

    private val flipPositive = listOf("우려 해소", "불확실성 해소", "악재 해소", "악재 선반영", "하락 멈", "급락 진정", "위기 넘", "적자 탈출", "적자 축소", "흑자 전환", "규제 완화", "관세 면제", "제재 해제", "밸류에이션 부담 완화", "조정 마무리")
    private val flipNegative = listOf("상승 제한", "반등 제한", "급등 부담", "고점 부담", "차익 실현", "상승세 꺾", "강세 둔화", "호재 소멸", "성장 둔화", "기대 못 미쳐", "기대 하회", "어닝 쇼크", "합병 무산", "인수 무산", "계약 무산", "수주 무산", "상장 무산", "협상 결렬", "합병 철회", "인수 철회", "합병 백지화", "인수 백지화")

    private fun scoreTextRaw(text: String): Double {
        var working = text
        var pts = 0.0
        for (p in flipPositive) {
            if (working.contains(p)) {
                pts += 2.0
                working = working.replace(p, " ")
            }
        }
        for (n in flipNegative) {
            if (working.contains(n)) {
                pts -= 2.0
                working = working.replace(n, " ")
            }
        }
        for (w in posStrong) if (working.contains(w)) pts += 2.0
        for (w in posMed) if (working.contains(w)) pts += 1.0
        for (w in negStrong) if (working.contains(w)) pts -= 2.0
        for (w in negMed) if (working.contains(w)) pts -= 1.0
        return pts
    }

    private val stockThemeRules = listOf(
        listOf("hbm", "sk하이닉스", "하이닉스") to listOf("SK하이닉스", "한미반도체", "삼성전자", "엔비디아"),
        listOf("삼성전자", "파운드리") to listOf("삼성전자", "하나마이크론", "리노공업", "원익IPS"),
        listOf("엔비디아", "ai", "인공지능", "데이터센터") to listOf("엔비디아", "SK하이닉스", "이수페타시스", "TSMC"),
        listOf("원전", "smr", "두산에너빌리티") to listOf("두산에너빌리티", "한전기술", "현대건설", "비에이치아이"),
        listOf("전력", "변압기", "일렉트릭") to listOf("HD현대일렉트릭", "효성중공업", "LS ELECTRIC", "제룡전기"),
        listOf("lg에너지솔루션", "lg엔솔", "배터리", "2차전지", "전고체", "에코프로") to listOf("LG에너지솔루션", "에코프로비엠", "포스코퓨처엠", "삼성SDI"),
        listOf("로봇", "휴머노이드", "자율주행", "테슬라") to listOf("테슬라", "레인보우로보틱스", "두산로보틱스", "현대차"),
        listOf("방산", "한화에어로", "현대로템", "lig넥스원") to listOf("한화에어로스페이스", "LIG넥스원", "현대로템", "한국항공우주"),
        listOf("조선", "한화오션", "삼성중공업") to listOf("HD한국조선해양", "한화오션", "삼성중공업", "HD현대중공업"),
        listOf("우주", "스페이스x", "spacex", "위성", "로켓") to listOf("한화에어로스페이스", "쎄트렉아이", "AP위성", "컨텍"),
        listOf("비만치료제", "릴리", "노보", "신약", "임상", "fda", "바이오") to listOf("삼성바이오로직스", "셀트리온", "알테오젠", "유한양행"),
        listOf("비트코인", "이더리움", "코인", "가상자산", "암호화폐") to listOf("우리기술투자", "한화투자증권", "코인베이스", "MSTR"),
        listOf("해킹", "랜섬웨어", "사이버", "보안") to listOf("안랩", "지니언스", "샌즈랩", "크라우드스트라이크"),
        listOf("유가", "wti", "브렌트", "석유", "호르무즈") to listOf("S-Oil", "흥구석유", "중앙에너비스", "GS"),
        listOf("금값", "은값", "구리", "원자재") to listOf("고려아연", "풍산", "LS", "엘컴텍"),
        listOf("금리", "연준", "fomc", "은행", "밸류업", "배당") to listOf("KB금융", "신한지주", "하나금융지주", "메리츠금융지주"),
        listOf("환율", "달러", "수출", "관세") to listOf("현대차", "기아", "삼성전자", "HD현대일렉트릭")
    )

    private val sectorDefaultStocks = mapOf(
        "반도체·AI" to listOf("삼성전자", "SK하이닉스", "한미반도체", "엔비디아"),
        "2차전지·전력" to listOf("LG에너지솔루션", "에코프로비엠", "HD현대일렉트릭", "두산에너빌리티"),
        "빅테크·로봇" to listOf("테슬라", "레인보우로보틱스", "현대차", "NAVER"),
        "방산·조선·우주" to listOf("한화에어로스페이스", "한화오션", "LIG넥스원", "현대로템"),
        "바이오·헬스" to listOf("삼성바이오로직스", "셀트리온", "알테오젠", "유한양행"),
        "금융·코인" to listOf("KB금융", "신한지주", "우리기술투자", "한화투자증권"),
        "거시·금리·환율" to listOf("KB금융", "현대차", "삼성전자", "KODEX 200"),
        "원자재·에너지" to listOf("S-Oil", "풍산", "고려아연", "GS"),
        "보안·사이버" to listOf("안랩", "지니언스", "샌즈랩", "파이오링크")
    )

    private val directCompanyList = listOf(
        "삼성전자", "SK하이닉스", "한미반도체", "엔비디아", "LG에너지솔루션", "삼성SDI", "에코프로", "에코프로비엠",
        "현대차", "기아", "테슬라", "스페이스X", "두산에너빌리티", "HD현대일렉트릭", "효성중공업",
        "한화에어로스페이스", "한화오션", "현대로템", "LIG넥스원", "삼성중공업",
        "삼성바이오로직스", "셀트리온", "알테오젠", "유한양행", "레인보우로보틱스", "두산로보틱스",
        "KB금융", "신한지주", "하나금융지주", "메리츠금융지주", "NAVER", "카카오",
        "애플", "마이크로소프트", "구글", "아마존", "메타", "TSMC", "AMD", "마이크론", "안랩", "S-Oil"
    )

    private fun findRelatedStocks(title: String, desc: String, sector: String): JSONArray {
        val lowTitle = title.lowercase(Locale.ROOT)
        val lowDesc = desc.lowercase(Locale.ROOT)
        val picked = LinkedHashSet<String>()

        // 1. Direct company mention in headline first
        for (comp in directCompanyList) {
            if (lowTitle.contains(comp.lowercase(Locale.ROOT))) {
                picked.add(comp)
            }
        }
        if (lowTitle.contains("lg엔솔")) picked.add("LG에너지솔루션")
        if (lowTitle.contains("한화에어로")) picked.add("한화에어로스페이스")
        if (lowTitle.contains("네이버")) picked.add("NAVER")

        // 2. Match theme rules on headline first, then description (word boundary for "ai")
        fun textMatchesRule(txt: String, kws: List<String>): Boolean {
            return kws.any { kw ->
                if (kw == "ai") Regex("(^|[^a-z])ai([^a-z]|$)").containsMatchIn(txt)
                else txt.contains(kw)
            }
        }
        for ((kws, stocks) in stockThemeRules) {
            if (textMatchesRule(lowTitle, kws)) {
                stocks.forEach { if (picked.size < 4) picked.add(it) }
                if (picked.size >= 4) break
            }
        }
        if (picked.isEmpty()) {
            for ((kws, stocks) in stockThemeRules) {
                if (textMatchesRule(lowDesc, kws)) {
                    stocks.forEach { if (picked.size < 4) picked.add(it) }
                    if (picked.size >= 4) break
                }
            }
        }
        if (picked.isEmpty() && sector != "기타·일반") {
            val fallback = sectorDefaultStocks[sector] ?: emptyList()
            fallback.take(3).forEach { picked.add(it) }
        }
        return JSONArray().apply { picked.take(4).forEach { put(it) } }
    }

    private fun detectMicroKeywords(title: String, desc: String): JSONArray {
        val lowTitle = title.lowercase(Locale.ROOT)
        val lowDesc = desc.lowercase(Locale.ROOT)
        val found = LinkedHashSet<String>()
        fun matchesKw(txt: String, kw: String): Boolean {
            if (kw.length <= 3 && kw.all { it in 'a'..'z' }) {
                return Regex("(^|[^a-z])$kw([^a-z]|$)").containsMatchIn(txt)
            }
            return txt.contains(kw)
        }
        for ((_, kws) in sectorRules) {
            for (kw in kws) {
                if (matchesKw(lowTitle, kw)) {
                    found.add(kw)
                    if (found.size >= 5) break
                }
            }
            if (found.size >= 5) break
        }
        if (found.size < 3 && lowDesc.isNotEmpty()) {
            for ((_, kws) in sectorRules) {
                for (kw in kws) {
                    if (matchesKw(lowDesc, kw)) {
                        found.add(kw)
                        if (found.size >= 5) break
                    }
                }
                if (found.size >= 5) break
            }
        }
        return JSONArray().apply { found.forEach { put(it) } }
    }

    private fun classifyAndScore(title: String, desc: String = ""): Triple<String, Int, String> {
        val lowTitle = title.lowercase(Locale.ROOT)
        val lowDesc = desc.lowercase(Locale.ROOT)
        val combined = "$lowTitle $lowDesc"

        var sector = "기타·일반"
        for ((secName, kws) in sectorRules) {
            if (kws.any { lowTitle.contains(it) }) {
                sector = secName
                break
            }
        }
        if (sector == "기타·일반" && lowDesc.isNotEmpty()) {
            for ((secName, kws) in sectorRules) {
                if (kws.any { lowDesc.contains(it) }) {
                    sector = secName
                    break
                }
            }
        }

        val reasons = mutableListOf<String>()
        if (flipPositive.any { combined.contains(it) }) reasons.add("우려해소 반전")
        if (flipNegative.any { combined.contains(it) }) reasons.add("부담·제한 반전")

        // Branch 1: Conjunction / clause splitting on title
        val splitters = listOf("에도 불구하고", "하지만", "반면", "그러나", "에도 ")
        var titleScore = 0.0
        var splitUsed = false
        for (sp in splitters) {
            val idx = lowTitle.indexOf(sp)
            if (idx > 2 && idx + sp.length < lowTitle.length - 2) {
                val head = lowTitle.substring(0, idx)
                val tail = lowTitle.substring(idx + sp.length)
                titleScore = scoreTextRaw(head) * 0.35 + scoreTextRaw(tail) * 1.7
                splitUsed = true
                reasons.add("역접분기")
                break
            }
        }
        if (!splitUsed) {
            titleScore = scoreTextRaw(lowTitle)
        }

        // Branch 2: Description context (0.3x weight; only reinforce, never flip a clear title signal)
        val descScore = if (lowDesc.isNotEmpty()) scoreTextRaw(lowDesc) * 0.3 else 0.0
        if (kotlin.math.abs(descScore) >= 0.5) reasons.add("본문반영")
        var total = titleScore + descScore

        // Branch 3: Macro & sector-specific branching
        if (combined.contains("금리 인하") || combined.contains("금리인하") || combined.contains("비둘기")) {
            total += 1.5
            reasons.add("금리완화")
        }
        if (combined.contains("금리 인상") || combined.contains("금리인상") || combined.contains("매파") || combined.contains("고금리 장기화")) {
            total -= 1.5
            reasons.add("금리긴축")
        }
        if (combined.contains("유가 급등") || combined.contains("유가 상승")) {
            total += if (sector == "원자재·에너지") 1.5 else -1.0
            reasons.add(if (sector == "원자재·에너지") "유가수혜" else "유가부담")
        }

        val dealTargets = listOf("합병", "인수", "계약", "수주", "상장", "협상", "제휴", "협력", "투자", "merger", "acquisition", "buyout")
        val collapseWords = listOf("무산", "결렬", "백지화", "철회", "불발", "파기", "좌초", "취소", "중단", "종료", "사실무근", "부인", "보류", "재검토", "원점", "삐걱", "난항", "제동", "포기", "침묵", "선 그", "선긋", "이견", "합의 안", "안 돼", "안돼", "안 하", "않기", "off", "scrap", "called off", "terminated", "denied", "halted", "ended", "paused")
        val isDealCollapse = dealTargets.any { lowTitle.contains(it) } && collapseWords.any { lowTitle.contains(it) }
        if (isDealCollapse) {
            // Strip any positive points that came from deal words in the title
            total = kotlin.math.min(total, 0.0) - 3.0
            reasons.add("딜·합병 무산")
        } else if (titleScore <= -1.5 && total > 0) {
            // Never let description flip a clearly negative title into positive
            total = titleScore
        }

        // Branch 4: News certainty multiplier (confirmed fundamentals vs rumors/forecasts)
        val confirmedKws = listOf("영업이익", "매출", "어닝", "수주", "계약", "fda", "승인", "배당", "자사주", "흑자", "공식", "확정", "체결")
        val rumorKws = listOf("전망", "예상", "가능성", "관측", "추정", "검토", "우려", "루머")
        if (!isDealCollapse && confirmedKws.any { combined.contains(it) }) {
            total *= 1.35
            reasons.add("확정재료")
        } else if (rumorKws.any { lowTitle.contains(it) }) {
            total *= 0.75
            reasons.add("전망·예상")
        }

        // Branch 5: On-device self-learned phrase weights from SQLite
        if (learnedWeights.isNotEmpty()) {
            var learnedDelta = 0.0
            for ((phrase, _) in extractPhrases(title)) {
                val w = learnedWeights[phrase]?.first ?: 0.0
                if (kotlin.math.abs(w) >= 0.25) {
                    learnedDelta += w * 0.45
                }
            }
            if (kotlin.math.abs(learnedDelta) >= 0.4) {
                total += learnedDelta
                reasons.add("🧠 학습반영")
            }
        }

        val finalScore = kotlin.math.round(total).toInt().coerceIn(-5, 5)
        if (reasons.isEmpty() && finalScore != 0) {
            reasons.add(if (finalScore > 0) "호재 키워드" else "악재 키워드")
        }
        return Triple(sector, finalScore, reasons.distinct().take(2).joinToString("·"))
    }

    private fun fetchRss(urlStr: String, defaultSource: String, region: String, limit: Int): List<JSONObject> {
        val list = mutableListOf<JSONObject>()
        try {
            val xml = httpGet(urlStr, 5000)
            val factory = XmlPullParserFactory.newInstance()
            val xpp = factory.newPullParser()
            xpp.setInput(StringReader(xml))
            var ev = xpp.eventType
            var inItem = false
            var title = ""
            var link = ""
            var desc = ""
            var pubDate = ""
            var src = defaultSource
            while (ev != XmlPullParser.END_DOCUMENT && list.size < limit) {
                when (ev) {
                    XmlPullParser.START_TAG -> {
                        val tag = xpp.name ?: ""
                        if (tag == "item") {
                            inItem = true
                            title = ""; link = ""; desc = ""; pubDate = ""; src = defaultSource
                        } else if (inItem) {
                            when (tag) {
                                "title" -> title = xpp.nextText().trim()
                                "link" -> link = xpp.nextText().trim()
                                "description" -> {
                                    val rawDesc = xpp.nextText()
                                    val noList = rawDesc.replace(Regex("<ol[\\s\\S]*?</ol>", RegexOption.IGNORE_CASE), " ")
                                    desc = noList.replace(Regex("<[^>]*>"), " ").trim()
                                }
                                "pubDate" -> pubDate = xpp.nextText().trim()
                                "source" -> {
                                    val s = xpp.nextText().trim()
                                    if (s.isNotEmpty()) src = s
                                }
                            }
                        }
                    }
                    XmlPullParser.END_TAG -> {
                        if (xpp.name == "item" && inItem) {
                            inItem = false
                            if (title.isNotEmpty() && link.isNotEmpty()) {
                                val koTitle = translateToKo(title)
                                val (sec, sc, reason) = classifyAndScore(koTitle, desc)
                                val stocks = findRelatedStocks(koTitle, desc, sec)
                                val obj = JSONObject()
                                obj.put("id", link)
                                obj.put("title", koTitle)
                                obj.put("link", link)
                                obj.put("source", src)
                                obj.put("region", region)
                                obj.put("ts", parsePubDate(pubDate))
                                obj.put("sector", sec)
                                obj.put("score", sc)
                                obj.put("reason", reason)
                                obj.put("stocks", stocks)
                                list.add(obj)
                            }
                        }
                    }
                }
                ev = xpp.next()
            }
        } catch (_: Exception) {}
        return list
    }

    private val relayBatchIndex = ConcurrentHashMap<String, Int>()

    private fun fetchFeedsRelay(key: String, feeds: List<Triple<String, String, Pair<String, Int>>>, maxItems: Int, force: Boolean, batchSize: Int = 5): JSONArray {
        val now = System.currentTimeMillis() / 1000L
        val existing = feedCache[key]?.second
        if (!force && existing != null) {
            return existing
        }
        val batch = if (existing == null || existing.length() == 0) {
            // First load: fetch initial core feeds together
            feeds.take(minOf(10, feeds.size))
        } else {
            // Relay rotation: pick next batchSize feeds each cycle
            val idx = relayBatchIndex[key] ?: 0
            val outBatch = mutableListOf<Triple<String, String, Pair<String, Int>>>()
            for (k in 0 until minOf(batchSize, feeds.size)) {
                outBatch.add(feeds[(idx + k) % feeds.size])
            }
            relayBatchIndex[key] = (idx + batchSize) % feeds.size
            outBatch
        }
        val futs = batch.map { (u, src, rp) ->
            pool.submit(Callable { fetchRss(u, src, rp.first, rp.second) })
        }
        val merged = mutableListOf<JSONObject>()
        for (f in futs) {
            try { merged.addAll(f.get()) } catch (_: Exception) {}
        }
        if (existing != null) {
            for (i in 0 until existing.length()) {
                merged.add(existing.getJSONObject(i))
            }
        }
        merged.sortByDescending { it.optLong("ts", 0L) }
        val seen = HashSet<String>()
        val out = JSONArray()
        for (it in merged) {
            val id = it.optString("id")
            if (seen.add(id)) {
                out.put(it)
                if (out.length() >= maxItems) break
            }
        }
        feedCache[key] = now to out
        return out
    }

    private fun fetchFeedsParallel(key: String, feeds: List<Triple<String, String, Pair<String, Int>>>, maxItems: Int, force: Boolean): JSONArray {
        return fetchFeedsRelay(key, feeds, maxItems, force, feeds.size)
    }

    private val dynamicSearchIndex = java.util.concurrent.atomic.AtomicInteger(0)
    private val dynamicQueryPool = listOf(
        "HBM4 OR 유리기판 OR CXL OR CoWoS when:1d",
        "변압기 OR HVDC OR SMR OR 전고체배터리 when:1d",
        "GLP-1 OR ADC OR 이중항체 OR FDA승인 when:1d",
        "스테이블코인 OR 비트코인 OR STO OR 밸류업 when:1d",
        "FOMC OR CPI OR PCE OR 환율 OR 관세 when:1d",
        "K2전차 OR 한화오션 OR 휴머노이드 OR 스페이스X when:1d"
    )

    private fun fetchKrTop(force: Boolean): JSONArray {
        val q = URLEncoder.encode("속보 OR 증시 OR 특징주 OR 급등 OR 급락 OR 공시 OR 합병 OR 수주 when:1d", "UTF-8")
        val dynQ = URLEncoder.encode(dynamicQueryPool[dynamicSearchIndex.getAndIncrement() % dynamicQueryPool.size], "UTF-8")
        val feeds = listOf(
            Triple("https://news.google.com/rss/search?q=$q&hl=ko&gl=KR&ceid=KR:ko", "실시간 속보", "kr" to 50),
            Triple("https://news.google.com/rss/search?q=$dynQ&hl=ko&gl=KR&ceid=KR:ko", "초미세 탐지", "kr" to 30),
            Triple("https://www.yna.co.kr/rss/news.xml", "연합뉴스", "kr" to 50),
            Triple("https://www.yna.co.kr/rss/economy.xml", "연합뉴스 경제", "kr" to 45),
            Triple("https://www.yna.co.kr/rss/industry.xml", "연합뉴스 산업", "kr" to 35),
            Triple("https://www.mk.co.kr/rss/30000001/", "매일경제", "kr" to 40),
            Triple("https://www.mk.co.kr/rss/30100041/", "매경 경제", "kr" to 40),
            Triple("https://www.mk.co.kr/rss/50200011/", "매경 증권", "kr" to 40),
            Triple("https://www.mk.co.kr/rss/50100032/", "매경 기업", "kr" to 35),
            Triple("https://www.fnnews.com/rss/r20/fn_realnews_all.xml", "파이낸셜뉴스", "kr" to 50),
            Triple("https://www.fnnews.com/rss/r20/fn_realnews_stock.xml", "파이낸셜 증권", "kr" to 45),
            Triple("https://www.asiae.co.kr/rss/all.htm", "아시아경제", "kr" to 45),
            Triple("https://news.sbs.co.kr/news/SectionRssFeed.do?sectionId=01&plink=RSSREADER", "SBS 뉴스", "kr" to 29),
            Triple("https://news.sbs.co.kr/news/SectionRssFeed.do?sectionId=02&plink=RSSREADER", "SBS 경제", "kr" to 29),
            Triple("https://rss.donga.com/economy.xml", "동아 경제", "kr" to 40),
            Triple("https://rss.donga.com/total.xml", "동아일보", "kr" to 35),
            Triple("https://www.khan.co.kr/rss/rssdata/economy_news.xml", "경향 경제", "kr" to 35),
            Triple("https://www.hani.co.kr/rss/economy/", "한겨레 경제", "kr" to 30),
            Triple("https://rss.etnews.com/Section901.xml", "전자신문", "kr" to 30),
            Triple("https://rss.etnews.com/Section902.xml", "전자신문 IT", "kr" to 30),
            Triple("https://news.google.com/rss/headlines/section/topic/BUSINESS?hl=ko&gl=KR&ceid=KR:ko", "경제", "kr" to 35),
            Triple("https://news.google.com/rss/headlines/section/topic/TECHNOLOGY?hl=ko&gl=KR&ceid=KR:ko", "테크·AI", "kr" to 30)
        )
        return fetchFeedsRelay("kr_top", feeds, 280, force, 7)
    }

    private fun fetchGlobalTop(force: Boolean): JSONArray {
        val q = URLEncoder.encode("stocks OR market OR breaking OR AI OR Fed OR earnings OR merger OR crypto when:1d", "UTF-8")
        val feeds = listOf(
            Triple("https://news.google.com/rss/search?q=$q&hl=en-US&gl=US&ceid=US:en", "US 속보", "global" to 45),
            Triple("https://search.cnbc.com/rs/search/combinedcms/view.xml?partnerId=wrss01&id=100003114", "CNBC", "global" to 30),
            Triple("https://search.cnbc.com/rs/search/combinedcms/view.xml?partnerId=wrss01&id=10000664", "CNBC Finance", "global" to 30),
            Triple("https://feeds.content.dowjones.io/public/rss/mw_topstories", "MarketWatch", "global" to 20),
            Triple("https://feeds.bbci.co.uk/news/business/rss.xml", "BBC Business", "global" to 35),
            Triple("https://feeds.bbci.co.uk/news/world/rss.xml", "BBC World", "global" to 30),
            Triple("https://feeds.bbci.co.uk/news/technology/rss.xml", "BBC Tech", "global" to 25),
            Triple("https://search.cnbc.com/rs/search/combinedcms/view.xml?partnerId=wrss01&id=100727362", "CNBC World", "global" to 30),
            Triple("https://search.cnbc.com/rs/search/combinedcms/view.xml?partnerId=wrss01&id=19854910", "CNBC Tech", "global" to 30),
            Triple("https://www.investing.com/rss/news.rss", "Investing", "global" to 20),
            Triple("https://techcrunch.com/feed/", "TechCrunch", "global" to 20),
            Triple("https://www.theguardian.com/uk/business/rss", "Guardian Biz", "global" to 30),
            Triple("https://rss.nytimes.com/services/xml/rss/nyt/Business.xml", "NYT Biz", "global" to 35),
            Triple("https://news.google.com/rss/headlines/section/topic/BUSINESS?hl=en-US&gl=US&ceid=US:en", "Global Biz", "global" to 35)
        )
        return fetchFeedsRelay("global_top", feeds, 260, force, 6)
    }

    private val companyTokens = setOf("삼성전자", "삼성", "sk하이닉스", "하이닉스", "엔비디아", "lg에너지솔루션", "lg엔솔", "lg", "에코프로", "테슬라", "스페이스x", "애플", "구글", "아마존", "메타", "마이크로소프트", "현대차", "기아", "한화에어로", "한화에어로스페이스", "현대로템", "한화오션", "삼성바이오", "셀트리온", "알테오젠", "유한양행", "카카오", "네이버", "tsmc", "amd", "마이크론", "오픈ai", "비트코인")

    private fun eventTokensOf(title: String): Pair<Set<String>, Set<String>> {
        var clean = title.lowercase(Locale.ROOT)
            .replace(Regex("\\s[-–—|]\\s[^-–—|]+$"), " ")
            .replace(Regex("\\[(속보|단독|종합|특징주|공시|마켓뷰|1보|2보)\\]"), " ")
            .replace(Regex("[^a-z0-9가-힣\\s]"), " ")
        // Canonicalize common event synonyms so "논의 종료" == "무산" == "결렬"
        clean = clean
            .replace("논의 종료", "무산")
            .replace("논의 중단", "무산")
            .replace("합의 안 돼", "무산")
            .replace("합의 안돼", "무산")
            .replace("백지화", "무산")
            .replace("결렬", "무산")
            .replace("전면 중단", "생산중단")
            .replace("생산 중단", "생산중단")
            .replace("사이버 공격", "해킹")
            .replace("랜섬웨어", "해킹")
        val all = clean.split(Regex("\\s+")).filter { it.length >= 2 && !learnStopwords.contains(it) }
        val companies = HashSet<String>()
        val events = HashSet<String>()
        for (t in all) {
            if (companyTokens.contains(t)) companies.add(t) else events.add(t)
        }
        return companies to events
    }

    private val tier1Sources = setOf("연합뉴스", "연합뉴스 경제", "연합뉴스 산업", "SBS 뉴스", "SBS 경제", "BBC World", "BBC Business", "BBC Tech", "CNBC", "CNBC Finance", "CNBC World", "CNBC Tech", "MarketWatch", "NYT Biz", "Guardian Biz")
    private val tier2Sources = setOf("매일경제", "매경 경제", "매경 증권", "매경 기업", "동아 경제", "동아일보", "경향 경제", "한겨레 경제", "파이낸셜뉴스", "파이낸셜 증권", "전자신문", "전자신문 IT", "아시아경제", "Investing", "TechCrunch")
    private val officialHints = listOf("공시", "금감원", "금융감독원", "한국거래소", "잠정실적", "확정실적", "공식 발표", "연준 발표", "fomc", "sec filing", "official", "중앙은행")
    private val clickbaitHints = listOf("충격", "경악", "대박", "무조건", "지금 안 사면", "알고 보니", "난리", "폭로", "충격적")
    private val rumorHints = listOf("?", "카더라", "찌라시", "루머", "소문", "가능성 제기", "할까", "될까", "갈까", "전망인가")
    private val promoHints = listOf("[ad]", "[pr]", "[기고]", "[칼럼]", "협찬", "브랜드뉴스", "제공]")

    private fun applyTrustWeight(item: JSONObject, dupCount: Int): JSONObject {
        val src = item.optString("source", "")
        val title = item.optString("title", "").lowercase(Locale.ROOT)
        val desc = item.optString("desc", "").lowercase(Locale.ROOT)
        val text = "$title $desc"

        var trust = when {
            tier1Sources.contains(src) -> 82
            tier2Sources.contains(src) -> 74
            else -> 52
        }
        val tags = mutableListOf<String>()

        if (dupCount >= 3) {
            trust += 18
            tags.add("교차 ${dupCount}곳")
        } else if (dupCount == 2) {
            trust += 10
            tags.add("교차 2곳")
        }
        if (officialHints.any { text.contains(it) }) {
            trust += 15
            tags.add("공식·공시")
        }
        if (promoHints.any { text.contains(it) }) {
            trust -= 38
            tags.add("홍보·기고")
        }
        if (clickbaitHints.any { title.contains(it) }) {
            trust -= 28
            tags.add("자극·낚시")
        }
        if (rumorHints.any { title.contains(it) }) {
            trust -= 18
            tags.add("추측·미확인")
        }

        trust = trust.coerceIn(10, 100)
        val nowSec = System.currentTimeMillis() / 1000L
        val ts = item.optLong("ts", 0L)
        val ageMin = if (ts <= 0L) 9999L else maxOf(0L, (nowSec - ts) / 60L)
        val timeMult = when {
            ageMin <= 30L -> 1.0
            ageMin <= 120L -> 0.8
            ageMin <= 360L -> 0.4
            else -> 0.0
        }
        val trustMult = when {
            trust >= 80 -> 1.0
            trust >= 55 -> 0.8
            else -> 0.35
        }
        val rawScore = item.optInt("score", 0)
        val combinedMult = trustMult * timeMult
        val weightedScore = when {
            rawScore == 0 || combinedMult <= 0.0 -> 0
            combinedMult >= 0.99 -> rawScore
            else -> {
                val s = kotlin.math.round(rawScore * combinedMult).toInt()
                if (s == 0) (if (rawScore > 0) 1 else -1) else s
            }
        }
        val trustTier = when {
            trust >= 80 -> "high"
            trust >= 55 -> "mid"
            else -> "low"
        }

        item.put("trust_score", trust)
        item.put("trust_tier", trustTier)
        item.put("trust_note", tags.take(2).joinToString("·"))
        item.put("age_min", ageMin)
        item.put("is_fresh", ageMin <= 30L)
        item.put("matched_kws", detectMicroKeywords(item.optString("title", ""), item.optString("desc", "")))
        if (weightedScore != rawScore) {
            item.put("raw_score", rawScore)
            item.put("score", weightedScore)
            item.put("sentiment", if (weightedScore > 0) "pos" else if (weightedScore < 0) "neg" else "neu")
        }
        return item
    }

    private fun dedupByEvent(list: List<JSONObject>, limit: Int): JSONArray {
        val nowSec = System.currentTimeMillis() / 1000L
        val freshCutoff = nowSec - 12L * 3600L
        val recentList = list.filter { it.optLong("ts", 0L) >= freshCutoff }
        val kept = mutableListOf<Triple<JSONObject, Set<String>, Set<String>>>()
        val dupCounts = mutableListOf<Int>()
        for (item in recentList) {
            val (cSet, eSet) = eventTokensOf(item.optString("title", ""))
            var matchedIdx = -1
            if (eSet.isNotEmpty()) {
                for (i in kept.indices) {
                    val (_, kc, ke) = kept[i]
                    val sharedEvent = eSet.intersect(ke).size
                    if (sharedEvent >= 2) {
                        val unionSize = eSet.union(ke).size
                        val overlap = sharedEvent.toDouble() / maxOf(1, minOf(eSet.size, ke.size))
                        val sameCompanyOrNoCompany = cSet.isEmpty() || kc.isEmpty() || cSet.intersect(kc).isNotEmpty()
                        if (sameCompanyOrNoCompany && (overlap >= 0.5 || sharedEvent >= 3 || (sharedEvent >= 2 && unionSize <= 6))) {
                            matchedIdx = i
                            break
                        }
                    }
                }
            }
            if (matchedIdx >= 0) {
                dupCounts[matchedIdx] = dupCounts[matchedIdx] + 1
            } else {
                kept.add(Triple(item, cSet, eSet))
                dupCounts.add(1)
                if (kept.size >= limit) break
            }
        }
        val out = JSONArray()
        for (i in kept.indices) {
            val obj = JSONObject(kept[i].first.toString())
            if (dupCounts[i] > 1) {
                obj.put("dup_count", dupCounts[i])
            }
            applyTrustWeight(obj, dupCounts[i])
            out.put(obj)
        }
        return out
    }

    private fun mergeKrGlobal(kr: JSONArray, gl: JSONArray, limit: Int): JSONArray {
        val list = mutableListOf<JSONObject>()
        val seen = HashSet<String>()
        for (i in 0 until kr.length()) {
            val it = kr.getJSONObject(i)
            if (seen.add(it.optString("id"))) list.add(it)
        }
        for (i in 0 until gl.length()) {
            val it = gl.getJSONObject(i)
            if (seen.add(it.optString("id"))) list.add(it)
        }
        list.sortByDescending { it.optLong("ts", 0L) }
        return dedupByEvent(list, limit)
    }

    private data class IdxDef(val sym: String, val label: String, val flag: String, val mult: Double)

    private val indexDefs = listOf(
        IdxDef("^KS11", "코스피", "🇰🇷", 1.0),
        IdxDef("^KQ11", "코스닥", "🇰🇷", 1.0),
        IdxDef("^IXIC", "나스닥", "🇺🇸", 1.0),
        IdxDef("^GSPC", "S&P500", "🇺🇸", 1.0),
        IdxDef("^DJI", "다우", "🇺🇸", 1.0),
        IdxDef("^N225", "닛케이225", "🇯🇵", 1.0),
        IdxDef("^HSI", "항셍", "🇭🇰", 1.0),
        IdxDef("^STOXX50E", "유로스톡스", "🇪🇺", 1.0),
        IdxDef("KRW=X", "원/달러", "💵", 1.0),
        IdxDef("JPYKRW=X", "원/100엔", "💴", 100.0),
        IdxDef("EURKRW=X", "원/유로", "💶", 1.0),
        IdxDef("GC=F", "금", "🥇", 1.0),
        IdxDef("SI=F", "은", "🥈", 1.0),
        IdxDef("CL=F", "WTI유가", "🛢️", 1.0),
        IdxDef("HG=F", "구리", "🟠", 1.0)
    )

    private fun fetchMarketIndices(force: Boolean): JSONArray {
        val now = System.currentTimeMillis() / 1000L
        if (!force) {
            idxCache["all"]?.let { (ts, arr) -> if (now - ts < 20) return arr }
        }
        val futs = indexDefs.map { def ->
            pool.submit(Callable {
                try {
                    val enc = URLEncoder.encode(def.sym, "UTF-8")
                    val raw = httpGet("https://query1.finance.yahoo.com/v8/finance/chart/$enc?interval=5m&range=1d", 4000)
                    val res = JSONObject(raw).getJSONObject("chart").getJSONArray("result").getJSONObject(0)
                    val meta = res.getJSONObject("meta")
                    val price = meta.optDouble("regularMarketPrice", 0.0) * def.mult
                    val prev = meta.optDouble("chartPreviousClose", price / def.mult) * def.mult
                    val diff = price - prev
                    val ratio = if (prev != 0.0) (diff / prev) * 100.0 else 0.0
                    val direction = when {
                        diff > 0 -> "RISING"
                        diff < 0 -> "FALLING"
                        else -> "UNCHANGED"
                    }
                    val priceStr = String.format(Locale.US, "%,.2f", price)
                    val changeStr = String.format(Locale.US, "%+,.2f", diff)
                    val ratioStr = String.format(Locale.US, "%.2f", ratio)
                    JSONObject()
                        .put("symbol", def.sym)
                        .put("label", def.label)
                        .put("flag", def.flag)
                        .put("mult", def.mult)
                        .put("price", priceStr)
                        .put("change", changeStr)
                        .put("ratio", ratioStr)
                        .put("direction", direction)
                } catch (_: Exception) {
                    null
                }
            })
        }
        val arr = JSONArray()
        for (f in futs) {
            try { f.get()?.let { arr.put(it) } } catch (_: Exception) {}
        }
        idxCache["all"] = now to arr
        return arr
    }

    private fun handleLoad(): JSONObject {
        val fKr = pool.submit(Callable { fetchKrTop(false) })
        val fGl = pool.submit(Callable { fetchGlobalTop(false) })
        val fIx = pool.submit(Callable { fetchMarketIndices(false) })
        val kr = fKr.get()
        val gl = fGl.get()
        val all = mergeKrGlobal(kr, gl, 40)
        val krSlice = JSONArray().apply { for (i in 0 until minOf(20, kr.length())) put(kr.get(i)) }
        val glSlice = JSONArray().apply { for (i in 0 until minOf(20, gl.length())) put(gl.get(i)) }
        return JSONObject()
            .put("all", all)
            .put("kr", krSlice)
            .put("global_news", glSlice)
            .put("indices", fIx.get())
    }

    private fun dedupArray(arr: JSONArray, limit: Int): JSONArray {
        val list = mutableListOf<JSONObject>()
        for (i in 0 until arr.length()) list.add(arr.getJSONObject(i))
        return dedupByEvent(list, limit)
    }

    private fun handleNews(tab: String, q: String, force: Boolean): JSONObject {
        val fIx = pool.submit(Callable { fetchMarketIndices(force) })
        val items = when (tab) {
            "kr" -> dedupArray(fetchKrTop(force), 220)
            "global" -> dedupArray(fetchGlobalTop(force), 200)
            "kw", "keyword" -> {
                val enc = URLEncoder.encode(q, "UTF-8")
                val feeds = listOf(
                    Triple("https://news.google.com/rss/search?q=$enc&hl=ko&gl=KR&ceid=KR:ko", "Google KR", "kr" to 35),
                    Triple("https://news.google.com/rss/search?q=$enc&hl=en-US&gl=US&ceid=US:en", "Google Global", "global" to 25)
                )
                dedupArray(fetchFeedsParallel("kw:$q", feeds, 60, force), 60)
            }
            else -> {
                val fKr = pool.submit(Callable { fetchKrTop(force) })
                val fGl = pool.submit(Callable { fetchGlobalTop(force) })
                mergeKrGlobal(fKr.get(), fGl.get(), 320)
            }
        }
        return JSONObject()
            .put("ok", true)
            .put("items", items)
            .put("indices", fIx.get())
            .put("cached", false)
            .put("fetched_at", System.currentTimeMillis() / 1000L)
    }

    private data class SectorWeather(val code: String, val icon: String, val label: String, val desc: String)

    private fun calcSectorWeather(score: Int, mom: Int, pos: Int, neg: Int, recentScore: Int): SectorWeather {
        return when {
            score <= -8 || (score <= -5 && mom <= -3) ->
                SectorWeather("storm", "⛈️", "태풍 경보", "강한 악재가 겹쳐 오늘 태풍이 몰아칠 듯해요")
            score <= -3 ->
                SectorWeather("rain", "🌧️", "비 내림", "악재가 쌓여 오늘 비가 내릴 듯한 흐름이에요")
            mom <= -4 || (recentScore <= -3 && score <= 1) ->
                SectorWeather("shower", "🌦️", "소나기 주의", "방금 악재가 떨어져 갑작스런 소나기 주의")
            score >= 8 && mom >= 0 ->
                SectorWeather("sunny_max", "☀️", "아주 맑음", "호재가 연달아 들어와 오늘 아주 맑아요")
            score >= 3 || (score >= 1 && mom >= 3) ->
                SectorWeather("sunny", "🌤️", "맑음", "전반적으로 온기가 도는 맑은 전망이에요")
            score in 1..2 ->
                SectorWeather("partly", "⛅", "구름 조금", "호재가 살짝 앞서지만 아직 눈치 장세예요")
            else ->
                SectorWeather("cloudy", "☁️", "흐림", "뚜렷한 재료 없이 구름 낀 관망세예요")
        }
    }

    private fun handleSentiment(force: Boolean): JSONObject {
        val fKr = pool.submit(Callable { fetchKrTop(force) })
        val fGl = pool.submit(Callable { fetchGlobalTop(force) })
        val fIx = pool.submit(Callable { fetchMarketIndices(force) })
        val items = mergeKrGlobal(fKr.get(), fGl.get(), 320)

        var net = 0; var pos = 0; var neg = 0; var neu = 0
        val buckets = LinkedHashMap<String, MutableList<JSONObject>>()
        for (i in 0 until items.length()) {
            val it = items.getJSONObject(i)
            val sec = it.optString("sector", "기타·일반")
            val sc = it.optInt("score", 0)
            net += sc
            if (sc > 0) pos++ else if (sc < 0) neg++ else neu++
            buckets.getOrPut(sec) { mutableListOf() }.add(it)
        }
        val nowSec = System.currentTimeMillis() / 1000L
        val secList = mutableListOf<JSONObject>()
        for ((sec, list) in buckets) {
            var sScore = 0; var sPos = 0; var sNeg = 0; var sNeu = 0; var recent2h = 0; var recentCnt = 0
            for (a in list) {
                val sc = a.optInt("score", 0)
                sScore += sc
                if (sc > 0) sPos++ else if (sc < 0) sNeg++ else sNeu++
                if (nowSec - a.optLong("ts", 0L) <= 7200L) {
                    recent2h += sc
                    recentCnt++
                }
            }
            val (mom, vel, spark) = getSectorMomentum(sec, sScore, list.size)
            val w = calcSectorWeather(sScore, mom, sPos, sNeg, recent2h)
            list.sortWith(compareByDescending<JSONObject> { kotlin.math.abs(it.optInt("score", 0)) }.thenByDescending { it.optLong("ts", 0L) })
            val arts = JSONArray()
            for (j in 0 until minOf(6, list.size)) arts.put(list[j])
            secList.add(
                JSONObject()
                    .put("sector", sec)
                    .put("score", sScore)
                    .put("recent_score", recent2h)
                    .put("recent_count", recentCnt)
                    .put("momentum", mom)
                    .put("velocity", vel)
                    .put("spark", spark)
                    .put("weather_code", w.code)
                    .put("weather_icon", w.icon)
                    .put("weather_label", w.label)
                    .put("weather_desc", w.desc)
                    .put("pos", sPos)
                    .put("neg", sNeg)
                    .put("neu", sNeu)
                    .put("total", list.size)
                    .put("stocks", JSONArray().apply { (sectorDefaultStocks[sec] ?: emptyList()).forEach { put(it) } })
                    .put("articles", arts)
            )
        }
        recordSectorSnapshots(secList)
        secList.sortWith(
            compareByDescending<JSONObject> { kotlin.math.abs(it.optInt("momentum", 0)) * 2 + kotlin.math.abs(it.optInt("recent_score", 0)) }
                .thenByDescending { kotlin.math.abs(it.optInt("score", 0)) }
        )
        val sectorsArr = JSONArray().apply { secList.forEach { put(it) } }
        val sunnySec = secList.filter { it.optString("weather_code") in listOf("sunny_max", "sunny") }.map { it.optString("sector") }
        val rainSec = secList.filter { it.optString("weather_code") in listOf("storm", "rain", "shower") }.map { it.optString("sector") }
        val mktW = calcSectorWeather(net / 2, 0, pos, neg, net / 2)
        val castParts = mutableListOf<String>()
        if (sunnySec.isNotEmpty()) castParts.add("☀️ 맑음: ${sunnySec.take(2).joinToString("·")}")
        if (rainSec.isNotEmpty()) castParts.add("🌧️ 비/태풍: ${rainSec.take(2).joinToString("·")}")
        val mktCast = if (castParts.isEmpty()) "전 섹터 대체로 구름 낀 관망세예요." else castParts.joinToString("  |  ")
        val summary = JSONObject()
            .put("net_score", net)
            .put("pos", pos)
            .put("neg", neg)
            .put("neu", neu)
            .put("total", items.length())
            .put("weather_icon", mktW.icon)
            .put("weather_label", mktW.label)
            .put("weather_cast", mktCast)
            .put("sunny_count", sunnySec.size)
            .put("cloudy_count", secList.size - sunnySec.size - rainSec.size)
            .put("rain_count", rainSec.size)
        val hotMap = HashMap<String, Pair<Int, Int>>() // kw -> (count, scoreSum)
        for (i in 0 until items.length()) {
            val it = items.getJSONObject(i)
            val sc = it.optInt("score", 0)
            val mArr = it.optJSONArray("matched_kws")
            if (mArr != null) {
                for (j in 0 until mArr.length()) {
                    val kw = mArr.optString(j, "")
                    if (kw.isNotEmpty()) {
                        val prev = hotMap[kw] ?: (0 to 0)
                        hotMap[kw] = (prev.first + 1) to (prev.second + sc)
                    }
                }
            }
        }
        val hotList = hotMap.entries
            .sortedWith(compareByDescending<Map.Entry<String, Pair<Int, Int>>> { it.value.first }.thenByDescending { kotlin.math.abs(it.value.second) })
            .take(24)
        val hotArr = JSONArray()
        for (e in hotList) {
            hotArr.put(JSONObject().put("kw", e.key).put("count", e.value.first).put("score", e.value.second))
        }
        val board = JSONObject()
            .put("summary", summary)
            .put("hot_keywords", hotArr)
            .put("sectors", sectorsArr)
            .put("all_articles", items)
        return JSONObject()
            .put("ok", true)
            .put("indices", fIx.get())
            .put("board", board)
            .put("fetched_at", System.currentTimeMillis() / 1000L)
    }

    private fun handleChart(sym: String, iv: String): JSONObject {
        val range = when (iv) {
            "1m" -> "7d"
            "5m" -> "1mo"
            "15m" -> "1mo"
            "1h" -> "6mo"
            "1d" -> "5y"
            "1wk" -> "10y"
            "1mo" -> "max"
            else -> "1mo"
        }
        val enc = URLEncoder.encode(sym, "UTF-8")
        val raw = httpGet("https://query1.finance.yahoo.com/v8/finance/chart/$enc?interval=$iv&range=$range", 5000)
        val res = JSONObject(raw).getJSONObject("chart").getJSONArray("result").getJSONObject(0)
        val meta = res.getJSONObject("meta")
        val tsArr = res.getJSONArray("timestamp")
        val quote = res.getJSONObject("indicators").getJSONArray("quote").getJSONObject(0)
        val opens = quote.getJSONArray("open")
        val highs = quote.getJSONArray("high")
        val lows = quote.getJSONArray("low")
        val closes = quote.getJSONArray("close")
        val mult = if (sym == "JPYKRW=X") 100.0 else 1.0
        val candles = JSONArray()
        for (i in 0 until tsArr.length()) {
            if (opens.isNull(i) || closes.isNull(i)) continue
            candles.put(
                JSONObject()
                    .put("t", tsArr.getLong(i))
                    .put("o", opens.getDouble(i) * mult)
                    .put("h", highs.getDouble(i) * mult)
                    .put("l", lows.getDouble(i) * mult)
                    .put("c", closes.getDouble(i) * mult)
            )
        }
        val label = indexDefs.firstOrNull { it.sym == sym }?.label ?: sym
        return JSONObject()
            .put("ok", true)
            .put("symbol", sym)
            .put("label", label)
            .put("interval", iv)
            .put("price", meta.optDouble("regularMarketPrice", 0.0) * mult)
            .put("prev", meta.optDouble("chartPreviousClose", 0.0) * mult)
            .put("candles", candles)
    }

    private fun ensureNotificationChannel() {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
            val nm = getSystemService(Context.NOTIFICATION_SERVICE) as NotificationManager
            val ch = NotificationChannel("wire_bot", "속보 봇 실시간 알림", NotificationManager.IMPORTANCE_DEFAULT)
            ch.description = "고신뢰 강한 재료 및 섹터 급변 알림"
            nm.createNotificationChannel(ch)
        }
    }

    private fun sendBotAlert(title: String, body: String) {
        if (!botNotifyEnabled) return
        if (Build.VERSION.SDK_INT >= 33 && checkSelfPermission(android.Manifest.permission.POST_NOTIFICATIONS) != PackageManager.PERMISSION_GRANTED) return
        try {
            val intent = Intent(this, MainActivity::class.java).apply {
                flags = Intent.FLAG_ACTIVITY_SINGLE_TOP or Intent.FLAG_ACTIVITY_CLEAR_TOP
            }
            val pi = PendingIntent.getActivity(this, 0, intent, PendingIntent.FLAG_IMMUTABLE or PendingIntent.FLAG_UPDATE_CURRENT)
            val b = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                Notification.Builder(this, "wire_bot")
            } else {
                @Suppress("DEPRECATION")
                Notification.Builder(this)
            }
            val notif = b.setSmallIcon(android.R.drawable.ic_dialog_info)
                .setContentTitle(title)
                .setContentText(body)
                .setAutoCancel(true)
                .setContentIntent(pi)
                .build()
            val nm = getSystemService(Context.NOTIFICATION_SERVICE) as NotificationManager
            nm.notify((System.currentTimeMillis() % 100000).toInt(), notif)
        } catch (_: Exception) {}
    }

    private fun addBotLog(kind: String, sector: String, title: String, detail: String) {
        try {
            val now = System.currentTimeMillis() / 1000L
            val db = learnDb.writableDatabase
            val cv = ContentValues().apply {
                put("ts", now)
                put("kind", kind)
                put("sector", sector)
                put("title", title.take(120))
                put("detail", detail.take(160))
            }
            db.insert("bot_logs", null, cv)
            db.delete("bot_logs", "id NOT IN (SELECT id FROM bot_logs ORDER BY id DESC LIMIT 80)", null)
        } catch (_: Exception) {}
    }

    private fun runBotCycle(kr: JSONArray, gl: JSONArray, indices: JSONArray) {
        val merged = mergeKrGlobal(kr, gl, 180)
        val firstPass = botSeenLinks.isEmpty()
        var kospiRatio = 0.0
        var nasdaqRatio = 0.0
        for (i in 0 until indices.length()) {
            val ix = indices.getJSONObject(i)
            when (ix.optString("symbol")) {
                "^KS11" -> kospiRatio = ix.optDouble("ratio", 0.0)
                "^IXIC" -> nasdaqRatio = ix.optDouble("ratio", 0.0)
            }
        }
        val marketBias = if (kotlin.math.abs(nasdaqRatio) > kotlin.math.abs(kospiRatio)) nasdaqRatio else kospiRatio

        val secScores = HashMap<String, Int>()
        for (i in 0 until merged.length()) {
            val it = merged.getJSONObject(i)
            val link = it.optString("link", "")
            val title = it.optString("title", "")
            val sec = it.optString("sector", "기타")
            val sc = it.optInt("score", 0)
            val trust = it.optInt("trust_score", 70)
            val dup = it.optInt("dup_count", 1)
            secScores[sec] = (secScores[sec] ?: 0) + sc

            val isNew = link.isNotEmpty() && botSeenLinks.add(link)
            if (isNew && !firstPass) {
                if (trust >= 80 && kotlin.math.abs(sc) >= 4) {
                    val tag = if (sc > 0) "📈 +$sc 호재" else "📉 $sc 악재"
                    addBotLog("alert", sec, title, "$tag · 신뢰 $trust")
                    sendBotAlert("[$sec] $tag (신뢰 $trust)", title)
                } else if (dup >= 3 && sc == 0) {
                    addBotLog("watch", sec, title, "🔎 교차 ${dup}곳 보도 · 중립(0점) 상태")
                }
            }

            // Self-evolution: when high-trust strong news contradicts actual major index move (>= 1.2%)
            if (kotlin.math.abs(marketBias) >= 1.2 && trust >= 75 && kotlin.math.abs(sc) >= 3 && link.isNotEmpty()) {
                val diverges = (sc > 0 && marketBias <= -1.2) || (sc < 0 && marketBias >= 1.2)
                if (diverges && botEvolvedLinks.add(link)) {
                    val delta = if (marketBias < 0) -0.35 else 0.35
                    val phrases = extractPhrases(title).filter { it.first.contains(" ") }.take(3)
                    if (phrases.isNotEmpty()) {
                        val db = learnDb.writableDatabase
                        val now = System.currentTimeMillis() / 1000L
                        db.beginTransaction()
                        try {
                            for ((phrase, _) in phrases) {
                                val prev = learnedWeights[phrase]
                                val nw = ((prev?.first ?: 0.0) + delta).coerceIn(-3.5, 3.5)
                                val nh = (prev?.second ?: 0) + 1
                                learnedWeights[phrase] = nw to nh
                                val cv = ContentValues().apply {
                                    put("phrase", phrase)
                                    put("weight", nw)
                                    put("hits", nh)
                                    put("updated_at", now)
                                }
                                db.insertWithOnConflict("learned_weights", null, cv, SQLiteDatabase.CONFLICT_REPLACE)
                            }
                            db.setTransactionSuccessful()
                        } finally {
                            db.endTransaction()
                        }
                        botEvolveCount += 1
                        getSharedPreferences("wire_bot_prefs", Context.MODE_PRIVATE)
                            .edit().putInt("evolve_count", botEvolveCount).apply()
                        val dirTxt = if (marketBias < 0) "시장 하락(${String.format(Locale.US, "%.2f", marketBias)}%)" else "시장 상승(+${String.format(Locale.US, "%.2f", marketBias)}%)"
                        addBotLog("evolve", sec, title, "🧬 자가보정: $dirTxt 괴리 감지 → ${phrases.joinToString(", ") { it.first }} 보정")
                    }
                }
            }
        }

        for ((sec, sc) in secScores) {
            val prev = botPrevSectorScores[sec]
            if (prev != null && kotlin.math.abs(sc - prev) >= 5) {
                val diff = sc - prev
                val diffTxt = if (diff > 0) "+$diff 급등" else "$diff 급락"
                addBotLog("surge", sec, "[$sec] 섹터 모멘텀 $diffTxt", "이전 ${prev}점 → 현재 ${sc}점")
                sendBotAlert("⚡ [$sec] 섹터 $diffTxt", "현재 섹터 점수 ${sc}점 (직전 대비 $diffTxt)")
            }
            botPrevSectorScores[sec] = sc
        }
    }

    private fun handleBotStatus(): JSONObject {
        val logs = JSONArray()
        try {
            val db = learnDb.readableDatabase
            db.rawQuery("SELECT ts, kind, sector, title, detail FROM bot_logs ORDER BY id DESC LIMIT 40", null).use { c ->
                while (c.moveToNext()) {
                    logs.put(
                        JSONObject()
                            .put("ts", c.getLong(0))
                            .put("kind", c.getString(1))
                            .put("sector", c.getString(2))
                            .put("title", c.getString(3))
                            .put("detail", c.getString(4))
                    )
                }
            }
        } catch (_: Exception) {}
        val learnedCnt = learnedWeights.size
        val xp = learnedCnt * 15 + botEvolveCount * 25
        val level = 1 + (xp / 100)
        val levelPct = xp % 100
        return JSONObject()
            .put("ok", true)
            .put("level", level)
            .put("xp", xp)
            .put("level_pct", levelPct)
            .put("learned_count", learnedCnt)
            .put("evolve_count", botEvolveCount)
            .put("notify_enabled", botNotifyEnabled)
            .put("logs", logs)
    }

    private fun handleBotNotifyToggle(enabled: Boolean): JSONObject {
        botNotifyEnabled = enabled
        getSharedPreferences("wire_bot_prefs", Context.MODE_PRIVATE)
            .edit().putBoolean("notify_enabled", enabled).apply()
        return JSONObject().put("ok", true).put("notify_enabled", botNotifyEnabled)
    }
}
