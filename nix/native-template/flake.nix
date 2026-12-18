{
  inputs.omegyu.url = "git+https://github.com/cryptware-io/omegyu?ref=refs/tags/v0.1.0&submodules=1";

  outputs =
    { omegyu, ... }:
    {
      devShells = builtins.mapAttrs (_: shells: { default = shells.native; }) omegyu.devShells;
    };
}
