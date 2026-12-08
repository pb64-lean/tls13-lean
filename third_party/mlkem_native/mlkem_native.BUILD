load("@rules_cc//cc:defs.bzl", "cc_library")

package(default_visibility = ["//visibility:public"])

exports_files(["LICENSE"])

cc_library(
    name = "mlkem768",
    srcs = ["mlkem/mlkem_native.c"],
    hdrs = glob(["mlkem/**/*.h"]),
    # The single compilation unit includes the portable arithmetic and Keccak
    # sources directly. Declare them as inputs without compiling them twice.
    textual_hdrs = glob([
        "mlkem/src/*.c",
        "mlkem/src/*.inc",
        "mlkem/src/fips202/*.c",
    ]),
    copts = [
        "-std=c90",
        "-Wall",
        "-Wextra",
    ],
    # src/common.h and the public mlkem_native.h read the same configuration.
    defines = [
        "MLK_CONFIG_PARAMETER_SET=768",
        "MLK_CONFIG_NAMESPACE_PREFIX=tls13_mlkem768",
        "MLK_CONFIG_NO_RANDOMIZED_API",
    ],
    includes = ["mlkem"],
)
