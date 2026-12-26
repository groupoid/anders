{
  description = "anders: Modal Homotopy Type System";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/b1b875982b17dabde9b4a37f3e229e74913e6db3";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs =
    {
      self,
      nixpkgs,
      flake-utils,
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        ocamlPackages = pkgs.ocamlPackages;
        pkg = ocamlPackages.buildDunePackage {
          pname = "anders";
          version = "5.12.1";
          src = ./.;
          nativeBuildInputs = [ ocamlPackages.menhir ];
          propagatedBuildInputs = [ ocamlPackages.zarith ];
        };
      in
      {
        packages.default = pkg;
        devShells.default = pkgs.mkShell {
          inputsFrom = [ pkg ];
        };
      }
    );
}
