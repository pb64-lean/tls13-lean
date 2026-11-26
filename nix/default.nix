# The nixpkgs snapshot and the Lean compiler built from it are pinned here, by
# hash, to their upstream sources; nothing is read from another repository of
# this organization. `config` is fixed so user-level nixpkgs configuration
# cannot change the result.
{ system ? builtins.currentSystem }:
let
  source = (builtins.fromJSON (builtins.readFile ./sources.json)).nixpkgs;
  nixpkgs = builtins.fetchTarball {
    url = "https://github.com/${source.owner}/${source.repo}/archive/${source.rev}.tar.gz";
    inherit (source) sha256;
  };
in
import nixpkgs {
  inherit system;
  config = {};
  overlays = [ (import ./lean-overlay.nix) ];
}
