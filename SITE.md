# Future Anders Book

This note is the closed list of future theory modules.
Each path is a placeholder in a directory that already exists.

## Scope

The scope is the theory menu of the nLab mathematics hub, the physics hub,
and the algebraic-geometry theories that sit beside the Stacks Project in `stacks/`.
One theory has one module. A wiki page is assigned to exactly one existing file,
named in the line under its directory, or to exactly one path below.
A page does not open a new path. Adding a theory means editing this note first.

People, seminars, references, redirects, and history essays have no module.
Philosophy stays essays. Discrete mathematics has no subject directory in the current tree, so it has no path.

Models of one theory share its module. Kan complexes, Θ-spaces, quasi-categories, and complete Segal
spaces share `quasicategory.anders`. Bicategories and tricategories share `bicategory.anders`.
Complicial sets, (∞,n)-categories, and the algebraic definitions of Batanin, Trimble,
and Grothendieck–Maltsiniotis share `complicial.anders`. Global equivariant homotopy
and equivariant stable homotopy share `homotopy/equivariant.anders`.
Rational parameterized stable homotopy shares `homotopy/rational.anders`.

Physical theories are filed by their formalism in the directories that exist.
The Stacks Project chapters that already have a file stay in that file.
The `stacks/` rows below are the algebraic-geometry theories that have no file yet.

## foundations/logic

Set theory and structural set theory are `set_theory.anders`.

- `foundations/logic/classical.anders` — classical logic, excluded middle, choice, and foundational axioms.
- `foundations/logic/constructive.anders` — constructive and predicative mathematics.
- `foundations/logic/internal.anders` — internal language.

## foundations/mltt

The existing files are Martin-Löf type theory, including the cubical interval.

- `foundations/mltt/observational.anders` — higher observational type theory.

## foundations/modal

Flat, sharp, the infinitesimal shape ℑ and the de Rham stack, the twisted modality, and simplicial type theory have files.

- `foundations/modal/shape.anders` — the shape modality and the points-to-pieces transform.
- `foundations/modal/reduction.anders` — the reduction modality and the infinitesimal flat modality, the two modalities adjoining ℑ.
- `foundations/modal/rheonomy.anders` — the fermionic, bosonic, and rheonomy modalities.

## mathematics/algebra

Universal algebra, groups, rings, Hopf algebras, homology of chain complexes, and Lie and Leibniz algebras have files.
Differential algebra of rings is `pythagor.anders` together with `stacks/commutative/differentials.anders`.

- `mathematics/algebra/representation.anders` — representation theory and ∞-representations.
- `mathematics/algebra/operad.anders` — operads, monads, higher algebraic theories, and cohomology of operads.
- `mathematics/algebra/linfty.anders` — L∞-algebras, Lie n-algebras, and their deformation theory.
- `mathematics/algebra/einfinity.anders` — A∞-rings and E∞-rings.

## mathematics/categories

The existing files are 1-category theory, monoidal and symmetric monoidal categories, Kan extensions, and descent.

- `mathematics/categories/bicategory.anders` — bicategories and tricategories.
- `mathematics/categories/quasicategory.anders` — quasi-categories, complete Segal spaces, Kan complexes, and Θ-spaces.
- `mathematics/categories/complicial.anders` — complicial sets, (∞,n)-categories, and the algebraic ∞-categories of Batanin, Trimble, and Grothendieck–Maltsiniotis.
- `mathematics/categories/modelcat.anders` — model categories and homotopical categories.
- `mathematics/categories/enriched.anders` — enriched categories.
- `mathematics/categories/infinity_monoidal.anders` — symmetric monoidal (∞,1)-categories.
- `mathematics/categories/dgcat.anders` — dg-categories and A∞-categories.
- `mathematics/categories/cobordism.anders` — the (∞,n)-category of cobordisms and the cobordism hypothesis.

## mathematics/topoi

Grothendieck toposes, cohesive toposes, and (∞,1)-toposes have files.

- `mathematics/topoi/elementary.anders` — elementary toposes.

## mathematics/homotopy

Synthetic homotopy, spheres, simplicial sets, and spectra have files.
Stable homotopy and the nine spectral sequences are `cohomology/stable.anders`.

- `mathematics/homotopy/equivariant.anders` — equivariant homotopy theory, including global and equivariant stable homotopy.
- `mathematics/homotopy/rational.anders` — rational homotopy theory, including rational parameterized stable homotopy.
- `mathematics/homotopy/chromatic.anders` — chromatic homotopy theory.
- `mathematics/homotopy/padic.anders` — p-adic homotopy theory.
- `mathematics/homotopy/directed.anders` — directed homotopy theory.
- `mathematics/homotopy/proper.anders` — proper homotopy theory.
- `mathematics/homotopy/parameterized.anders` — parameterized homotopy theory.
- `mathematics/homotopy/persistent.anders` — persistent homotopy theory.
- `mathematics/homotopy/discrete.anders` — discrete homotopy theory.
- `mathematics/homotopy/localic.anders` — localic homotopy theory.
- `mathematics/homotopy/spin.anders` — spin, string, and fivebrane structures.

## mathematics/cohomology

Eilenberg–MacLane cohomology, the Eilenberg–Steenrod interface, Čech cohomology, group cohomology, and Chevalley–Eilenberg cohomology are `eilenberg.anders`.
The nine spectral sequences, including the chromatic spectral sequence and the Hochschild–Serre spectral sequence, are `stable.anders`.
BV-BRST is `brst.anders`.
Supergeometry is `supergeo.anders`.
Étale, crystalline, and de Rham cohomology have files.

- `mathematics/cohomology/ktheory.anders` — topological and algebraic K-theory.
- `mathematics/cohomology/elliptic.anders` — elliptic cohomology and tmf.
- `mathematics/cohomology/cobordism.anders` — complex cobordism.
- `mathematics/cohomology/motivic.anders` — motivic cohomology.
- `mathematics/cohomology/hochschild.anders` — Hochschild cohomology and cyclic cohomology.
- `mathematics/cohomology/differential.anders` — differential cohomology, Deligne cohomology, and Chern–Weil classes.
- `mathematics/cohomology/dolbeault.anders` — Dolbeault cohomology.
- `mathematics/cohomology/equivariant.anders` — equivariant cohomology.
- `mathematics/cohomology/hyper.anders` — hypercohomology.
- `mathematics/cohomology/relative.anders` — relative cohomology.
- `mathematics/cohomology/twisted_cohom.anders` — twisted cohomology and local systems.
- `mathematics/cohomology/anomaly.anders` — quantum anomalies and the Green–Schwarz mechanism.

## mathematics/geometry

Synthetic differential geometry, including microlinearity and the integration axiom as further structure of that theory, is `sdg.anders`.
Manifolds, bundles, and Cartan geometry are `manifold.anders`, `bundle.anders`, and `cartan.anders`.
`cartan.anders` holds connections, curvature, differential forms, G-structures, and Klein geometry.
Schemes as functors of points and the Nisnevich topology have files.

- `mathematics/geometry/diffeology.anders` — diffeological spaces and Frölicher spaces.
- `mathematics/geometry/smoothset.anders` — smooth sets, sheaves on Cartesian spaces.
- `mathematics/geometry/smoothgrpd.anders` — Lie groupoids and smooth ∞-groupoids.
- `mathematics/geometry/liegroup.anders` — Lie groups, Lie 2-groups, and smooth ∞-groups.
- `mathematics/geometry/difftop.anders` — differential topology: Morse theory, surgery, and the h-cobordism theorem.
- `mathematics/geometry/sag.anders` — synthetic algebraic geometry.
- `mathematics/geometry/symplectic.anders` — symplectic, Poisson, and multisymplectic geometry.
- `mathematics/geometry/riemannian.anders` — Riemannian geometry, including Euclidean, hyperbolic, and elliptic geometry.
- `mathematics/geometry/complex.anders` — complex manifolds.
- `mathematics/geometry/conformal.anders` — conformal geometry, vertex algebras, and the WZW model.
- `mathematics/geometry/jet.anders` — jet bundles, D-modules, and the variational bicomplex.
- `mathematics/geometry/lagrangian.anders` — Lagrangian and Hamiltonian mechanics.
- `mathematics/geometry/fieldtheory.anders` — classical field theory.
- `mathematics/geometry/noncommutative.anders` — noncommutative geometry and noncommutative algebraic geometry.
- `mathematics/geometry/higher.anders` — higher differential geometry, derived smooth manifolds, and dg-manifolds.
- `mathematics/geometry/orbifold.anders` — orbifolds.
- `mathematics/geometry/optics.anders` — waves and optics.
- `mathematics/geometry/yangmills.anders` — Yang–Mills theory, QED, QCD, instantons, and higher gauge theory.
- `mathematics/geometry/lorentz.anders` — Lorentzian geometry: signature, causal structure, and time orientation.
- `mathematics/geometry/special_rel.anders` — special relativity.
- `mathematics/geometry/general_rel.anders` — general relativity.
- `mathematics/geometry/blackhole.anders` — black holes.
- `mathematics/geometry/kaluzaklein.anders` — Kaluza–Klein theory.
- `mathematics/geometry/bfgravity.anders` — gravity as a BF-theory.
- `mathematics/geometry/supergravity.anders` — supergravity.
- `mathematics/geometry/quantization.anders` — prequantum geometry, geometric quantization, and deformation quantization.
- `mathematics/geometry/tqft.anders` — topological quantum field theory, Chern–Simons theory, Dijkgraaf–Witten theory, and AKSZ theory.
- `mathematics/geometry/string.anders` — sigma-models, string theory, the B-field, the RR-field, the C-field, and the 6d (2,0) theory.
- `mathematics/geometry/standard.anders` — the Standard Model and grand unified theories.

## mathematics/analysis

General topology, real and complex analysis, measure, distributions, Hilbert space, and the Riemann hypothesis have files.

- `mathematics/analysis/probability.anders` — probability.
- `mathematics/analysis/nonstandard.anders` — nonstandard analysis.
- `mathematics/analysis/operator.anders` — operator algebras.
- `mathematics/analysis/fourier.anders` — Fourier analysis.
- `mathematics/analysis/quantum.anders` — quantum mechanics and quantum information, including Bell’s theorem, the Kochen–Specker theorem, and Gleason’s theorem.
- `mathematics/analysis/aqft.anders` — the Wightman axioms, Haag–Kastler nets, modular theory, and the spin-statistics theorem.
- `mathematics/analysis/renormalization.anders` — perturbative quantum field theory, renormalization, and effective field theory.
- `mathematics/analysis/pathintegral.anders` — path-integral quantization.
- `mathematics/analysis/integrable.anders` — integrable systems.
- `mathematics/analysis/thermo.anders` — thermodynamics and statistical mechanics.

## stacks/commutative

Galois theory has a file.

- `stacks/commutative/almost.anders` — almost rings.
- `stacks/commutative/f1.anders` — geometry over the field with one element.
- `stacks/commutative/witt.anders` — Witt vectors.
- `stacks/commutative/pdivisible.anders` — p-divisible groups.

## stacks/sites

The fpqc topology has a file.
The Nisnevich topology is `mathematics/geometry/nisnevich.anders`.
With the two modules below and the two that follow them, the Grothendieck topologies of this menu are Zariski, étale, smooth, fppf, fpqc, and Nisnevich.
Syntomic cohomology is under `stacks/cohomology`.

- `stacks/sites/zariski.anders` — the Zariski site.
- `stacks/sites/etale.anders` — the étale site.
- `stacks/sites/smooth.anders` — the smooth site.
- `stacks/sites/fppf.anders` — the fppf site.

## stacks/schemes

Schemes, affine and projective schemes, morphisms, divisors, blow-ups, formal schemes, and group schemes have files.

- `stacks/schemes/indscheme.anders` — ind-schemes.

## stacks/spaces

Algebraic spaces, algebraic stacks, Artin stacks, and moduli stacks have files.

- `stacks/spaces/dm.anders` — Deligne–Mumford stacks.

## stacks/varieties

Varieties, curves, surfaces, Chow groups, and arithmetic geometry have files.

- `stacks/varieties/abelian_var.anders` — abelian varieties.

## stacks/cohomology

Sheaf cohomology, coherent cohomology, étale cohomology, crystalline cohomology, pro-étale cohomology, de Rham cohomology, and Weil cohomology have files.

- `stacks/cohomology/syntomic.anders` — syntomic cohomology.
- `stacks/cohomology/ladic.anders` — ℓ-adic cohomology.
- `stacks/cohomology/rigid.anders` — rigid cohomology.
- `stacks/cohomology/hodge.anders` — Hodge cohomology.

## stacks/derived

The derived category, triangulated categories, and derived quasi-coherent sheaves have files.

- `stacks/derived/spectral.anders` — spectral algebraic geometry, derived schemes, and dg-schemes.
- `stacks/derived/mirror.anders` — homological mirror symmetry, the A-model, and the B-model.

## stacks/deformations

Schlessinger’s conditions, Artin approximation, and obstruction theory have files.

- `stacks/deformations/derived_def.anders` — derived deformation theory.

## Author

* Maksym Sokhatskyi
