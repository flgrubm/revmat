# The platforms Lean publishes release binaries for that nixpkgs still
# builds -- it dropped x86_64-darwin, and so do we. Every per-system output
# (package, devshell, formatter, checks) is instantiated once per entry, so
# this is a list of where the project may actually run, not
# `lib.systems.flakeExposed'.
{
  systems = [
    "x86_64-linux"
    "aarch64-linux"
    "aarch64-darwin"
  ];
}
