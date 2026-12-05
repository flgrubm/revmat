# The Lean toolchain: elan from nixpkgs, which puts `lean' and `lake' proxies
# in the shell that run -- and on first use download into ~/.elan -- the
# release named in `lean-toolchain'. That is the Lean community's standard
# setup, and for a Mathlib project the only workable one: Mathlib tracks
# Lean release candidates, its oleans come from `lake exe cache get' rather
# than from any build we could describe to nix, and `lake update' rewrites
# lean-toolchain to whatever Mathlib moved to. nixpkgs' elan patches the
# downloaded binaries for NixOS (patchelf against the store's loader), so
# nothing else is needed on either NixOS or a conventional distribution.
#
# What nix pins, then, is elan and the tooling around the project; what
# lean-toolchain and lake-manifest.json pin is the toolchain and Mathlib,
# and the two never disagree because Lake keeps the first in step with the
# second. Nothing else in the flake reads lean-toolchain.
#
# A C compiler (`cc') is the one extra: doc-gen4 and its dependencies
# (sqlite, md4c) compile C sources through Lake, and the toolchain's
# bundled clang is not on PATH.
#
# The `lean' template of this flake's origin, for projects without Mathlib,
# swaps this file for one that fetches the release named in lean-toolchain
# into the store (lean4-nix) and builds the project with `nix build'.
{
  perSystem =
    { pkgs, ... }:
    {
      devshells.default.devshell.packages = [
        pkgs.elan
        pkgs.gcc
      ];
    };
}
