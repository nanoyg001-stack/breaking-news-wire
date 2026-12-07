plugins {
    id("com.android.application")
    id("org.jetbrains.kotlin.android")
}

android {
    namespace = "com.pickle.breakingnews"
    compileSdk = 34

    signingConfigs {
        create("fixed") {
            storeFile = file("app-signing.p12")
            storeType = "PKCS12"
            storePassword = "pickle2026"
            keyAlias = "pickleapp"
            keyPassword = "pickle2026"
        }
    }

    defaultConfig {
        applicationId = "com.pickle.breakingnews4"
        minSdk = 24
        targetSdk = 34
        versionCode = 12
        versionName = "2.1"
    }

    buildTypes {
        debug {
            signingConfig = signingConfigs.getByName("fixed")
        }
        release {
            isMinifyEnabled = false
            signingConfig = signingConfigs.getByName("fixed")
        }
    }

    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }

    kotlinOptions {
        jvmTarget = "17"
    }
}
