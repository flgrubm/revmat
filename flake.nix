{
  description = "A Lean 4 project depending on Mathlib";

  inputs = {
    # The project-hosted channel tarball, not `github:nixos/nixpkgs/...': the
    # same Hydra-tested revision, zstd-compressed and off GitHub's rate
    # limits. channels.nixos.org answers with an immutable releases.nixos.org
    # URL carrying `rev' and `lastModified' (the Lockable HTTP Tarball
    # Protocol), so the lock still records the revision and `nix flake update'
    # works as before.
    # `nixpkgs-unstable' rather than `nixos-unstable': this flake builds no
    # NixOS system, and that channel advances sooner.
    # No other input has a project-hosted tarball; they stay on GitHub.
    nixpkgs.url = "https://channels.nixos.org/nixpkgs-unstable/nixexprs.tar.zst";

    flake-parts = {
      url = "github:hercules-ci/flake-parts";
      inputs.nixpkgs-lib.follows = "nixpkgs";
    };

    # Upstream moved from vic/ to denful/ (the old URL is a GitHub redirect).
    import-tree.url = "github:denful/import-tree";

    devshell = {
      url = "github:numtide/devshell";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    treefmt-nix = {
      url = "github:numtide/treefmt-nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = inputs: inputs.flake-parts.lib.mkFlake { inherit inputs; } (inputs.import-tree ./modules);
}
