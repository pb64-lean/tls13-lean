# The package-set snapshot is independent of the Bazel rules revision.
# Select the project's Lean + Std compiler after importing its base overlay.
{ system ? builtins.currentSystem }:
let
  source = (builtins.fromJSON (builtins.readFile ./sources.json)).rules_lean;
  rulesLean = builtins.fetchTarball {
    inherit (source) url sha256;
  };
  pkgs = import (rulesLean + "/nixpkgs.nix") { inherit system; };
in
pkgs.extend (import ./lean-overlay.nix)
