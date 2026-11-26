# rules_nixpkgs passes these optional arguments; the project pin owns configuration.
{ system ? builtins.currentSystem, ... }:
import ./. { inherit system; }
