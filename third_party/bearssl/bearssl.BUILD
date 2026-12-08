package(default_visibility = ["//visibility:public"])

load("@rules_cc//cc:defs.bzl", "cc_library")

exports_files(["LICENSE.txt"])

cc_library(
    name = "aes_gcm",
    srcs = [
        "src/aead/gcm.c",
        "src/codec/dec32le.c",
        "src/codec/enc32le.c",
        "src/config.h",
        "src/hash/ghash_ctmul64.c",
        "src/inner.h",
        "src/symcipher/aes_ct64.c",
        "src/symcipher/aes_ct64_ctr.c",
        "src/symcipher/aes_ct64_enc.c",
    ],
    hdrs = glob(["inc/*.h"]),
    includes = ["inc", "src"],
)
