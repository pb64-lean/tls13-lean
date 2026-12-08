package(default_visibility = ["//visibility:public"])

load("@rules_cc//cc:defs.bzl", "cc_library")

exports_files(["LICENSE"])

# Fiat-Crypto emits static functions for direct inclusion by field wrappers.
cc_library(
    name = "fiat_nist",
    hdrs = [
        "fiat-c/src/p224_64.c",
        "fiat-c/src/p256_64.c",
        "fiat-c/src/p384_64.c",
        "fiat-c/src/p384_scalar_64.c",
        "fiat-c/src/p521_64.c",
    ],
    includes = ["fiat-c/src"],
)
