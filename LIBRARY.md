# Anders Library

This note lists every module in `library/`.

## Scope

The Anders Library has four divisions:
1) `foundations/` (for foundational mathematics, FM),
2) `mathematics/` (for general mathematics,      GM),
3) `spheres/`     (for algebraic topology,       AT),
4) `stacks/`      (for algebraic geometry,       AG).

## library

The book is the import root of the library.

| Module                     | Description |
| -------------------------- | ----------- |
| `book.anders`              | imports every library module once into one context. |

## foundations/logic

Logic is the theory of propositions, proofs, and the languages that state them:
Hilbert systems, constructive sets, the internal language, and the encodings of classical principles.

| Module                     | Description |
| -------------------------- | ----------- |
| `aristotle.anders`         | Aristotelian syllogistic, square of opposition, categorical propositions, and moods. |
| `awodey.anders`            | an impredicative encoding of inductive types. |
| `ch.anders`                | a port of the Flypitch encoding of the continuum hypothesis. |
| `classical.anders`         | excluded middle as a type, and a choice function on a relation. |
| `constructive.anders`      | a Bishop set. |
| `favonia.anders`           | transport, coercion, and congruence, and a nonduality encoding. |
| `hlyvenko.anders`          | the double-negation translation between intuitionistic and classical propositional logic. |
| `internal.anders`          | the Mitchell–Bénabou language of an elementary topos. |
| `kraus.anders`             | categories with families as an internal model of type theory. |
| `mipham.anders`            | ten unit types naming the stages of Mipham's formal philosophy. |
| `rf.anders`                | Gödel–Kleene primitive and μ-recursive functions formalized constructively in MLTT. |
| `sentence.anders`          | two sentence codes, a sentence and its negation, with negation an involution. |
| `set_theory.anders`        | Aczel's iterative hierarchy as constructive set theory. |
| `systems.anders`           | Hilbert-style deductive systems for propositional logic. |

## foundations/mltt

Martin-Löf type theory is the theory of types and terms: empty and unit types, products, sums, numbers,
finite collections, and a syntax of the theory.

| Module                     | Description |
| -------------------------- | ----------- |
| `bool.anders`              | booleans. |
| `either.anders`            | coproducts. |
| `fin.anders`               | finite sets. |
| `inductive.anders`         | induction for the empty type and the unit type. |
| `lambda.anders`            | a tagged syntax of variables, universes, products, abstractions, and applications. |
| `linear.anders`            | linear implication. |
| `list.anders`              | lists. |
| `maybe.anders`             | the option type. |
| `mltt.anders`              | a reality check of paths, identity, and the dependent product. |
| `nat.anders`               | natural numbers. |
| `natw.anders`              | homotopy natural numbers. |
| `observational.anders`     | observational equality. |
| `pi.anders`                | dependent products. |
| `proto.anders`             | negation and composition of functions. |
| `sigma.anders`             | dependent sums. |
| `stream.anders`            | a stream, a function from the natural numbers, with head, tail, cons, and bisimilarity. |
| `vec.anders`               | vectors. |

## foundations/modal

A modality is an operator on types, with the flat, sharp, infinitesimal, shape, reduction, rheonomy,
and twisted operators, and the modal dependent product of simplicial type theory.

| Module                     | Description |
| -------------------------- | ----------- |
| `flat.anders`              | the flat modality. |
| `infinitesimal.anders`     | the infinitesimal modality ℑ, coreduction, and the de Rham stack. |
| `modality.anders`          | a modality. |
| `reduction.anders`         | reduction and the infinitesimal-flat modality, the two operators adjoining ℑ. |
| `rheonomy.anders`          | the fermionic, bosonic, and rheonomy operators. |
| `shape.anders`             | the shape modality, with unit and multiplication. |
| `sharp.anders`             | the sharp modality. |
| `stt.anders`               | the modal dependent product of simplicial type theory. |
| `twisted.anders`           | the twisted modality. |

## foundations/univalent

Univalent foundations takes identity to be a path and cuts propositions, sets, and equivalences out of paths.

| Module                     | Description |
| -------------------------- | ----------- |
| `cartesian.anders`         | coercion along the endpoints of the interval. |
| `equiv.anders`             | equivalences. |
| `extensionality.anders`    | function extensionality. |
| `hedberg.anders`           | stability and discreteness, and the sets they determine. |
| `iso.anders`               | isomorphisms. |
| `path.anders`              | path types. |
| `prop.anders`              | propositions. |

## mathematics/algebra

Algebra is the theory of operations and equations, from monoids, groups, and rings through Hopf,
Lie, and universal algebra to representations, operads, and higher rings.

| Module                     | Description |
| -------------------------- | ----------- |
| `affine.anders`            | the affine group M_s = 𝔾_m ⋉ 𝔾_a^s, Kummer subgroups, and Sah's cocycle identity. |
| `ainfty.anders`            | A∞-spaces, Segal spine equivalences, and non-symmetric A∞-operads. |
| `algebra.anders`           | the aggregator of the basic algebraic modules. |
| `char0.anders`             | characteristic-zero fields, integer embeddings, and ℤ-linear combinations. |
| `deriv.anders`             | derivations over a field, universal Kähler differentials Ω¹_{F/ℚ}, and the univariate polynomial chain rule. |
| `einfty.anders`            | a monoid whose higher homotopies are further data. |
| `expfield.anders`          | exponential fields, exponential graphs, and the statement of Schanuel's conjecture. |
| `field.anders`             | integral domains, division rings, and fields. |
| `group.anders`             | monoids, groups, and abelian groups. |
| `homology.anders`          | kernels, images, and the homology of group homomorphisms. |
| `hopfalg.anders`           | Hopf algebras and convolution. |
| `int.anders`               | integers. |
| `jet.anders`               | binomial jet-space counting, the constructive least number principle, and Section 5.1/7 asymptotic bounds. |
| `lie.anders`               | Lie algebras and Leibniz algebras. |
| `linear.anders`            | vector spaces and linear maps. |
| `linfty.anders`            | ℕ-graded L∞-algebras: a differential, a binary bracket, and a ternary bracket with the degree-zero homotopy Jacobi identity. |
| `linind.anders`            | linear independence over a field, dual functional prescribing, Steinitz exchange, and finite-dimensional rank bounds. |
| `operad.anders`            | non-symmetric operads of positive arity, with partial composition, the terminal operad, and algebras over it. |
| `order.anders`             | ordered commutative rings. |
| `poly.anders`              | multivariate integer polynomials, algebraic independence, double-negation stability, and two-variable elimination lemmas. |
| `pythagor.anders`          | the irrationality of √p and the categories underlying the Pythagorean interpretations. |
| `rat.anders`               | formal rationals over a characteristic-zero field, derivation vanishing on ℚ, and the equivalence of ℤ- and ℚ-linear independence. |
| `representation.anders`    | a monoid acting on a carrier, with unit and associativity paths. |
| `ring.anders`              | rings, ideals, and modules. |
| `subgroup.anders`          | subgroups, normal subgroups, and factor groups. |
| `super.anders`             | ℤ/2-graded modules and superalgebras. |
| `susy.anders`              | supersymmetry of one supercharge: a unital operator algebra over a scalar with square equal to −1, Witten parity, the extended charge, the N = 2, 3, 4 records, transport of eigenvectors, and the concurrence predicate. |
| `transcendence.anders`     | transcendence degree lower bounds via injective algebraic-independence witnesses. |
| `ualgebra.anders`          | Birkhoff signatures and their algebras. |
| `valuation.anders`         | discrete vanishing orders on formal power series and multiplicative injectivity modulo high order. |

## mathematics/analysis

Analysis is the theory of limits, measure, operators, and quantum systems,
from general topology and the real line through distributions and Hilbert
space to quantum mechanics and field theory.

| Module                     | Description |
| -------------------------- | ----------- |
| `adelic.anders`            | adelic comparison for tensors and Hodge filtrations: weighted expected gap identity, filtration displacement metric, and simultaneous selection via union bound. |
| `aqft.anders`              | a net of local algebras. |
| `bell.anders`              | a Bell experiment: settings, observables, and a scalar correlation. |
| `borel.anders`             | Borel sets and σ-algebras generated by a family. |
| `cexp.anders`              | formal exponential power series, the Cauchy product Leibniz rule and exponential homomorphism, complex exponential fields, and integer exponential laws. |
| `complex.anders`           | complex analysis. |
| `distribution.anders`      | distributions in the sense of Schwartz. |
| `fourier.anders`           | a Fourier pair. |
| `fredholm.anders`          | normed spaces, the Bochner integral, and Fredholm operators. |
| `gleason.anders`           | a measure on the observables of a quantum system. |
| `hilbert.anders`           | Hilbert space and inner product spaces. |
| `integrable.anders`        | commuting flows. |
| `kochenspecker.anders`     | a valuation of the observables of a quantum system. |
| `l2.anders`                | L² spaces. |
| `laurent.anders`           | an ordered metric line and its Laurent analogues. |
| `monodromy.anders`         | wire size calculus, flag-state size formulas with Hodge symmetry, the density test, Smith normal form codimension bounds, and Section 7 monodromy reductions. |
| `nonstandard.anders`       | a hyperreal line. |
| `operator.anders`          | C*-algebras over a scalar involution, with positivity, star ideals, the B*-identity, states, and unital representations. GNS and Gelfand–Naimark are interfaces. |
| `pathintegral.anders`      | an amplitude of histories. |
| `probability.anders`       | a probability space. |
| `qinfo.anders`             | a quantum channel between two quantum systems. |
| `quantum.anders`           | a quantum system: an inner product space and observables acting on its carrier. |
| `real.anders`              | the Escardó–Simpson interval object, the real line as a quotient of dyadic scalings with laws on representatives, a midpoint integral, and the HoTT Book Cauchy reals and Dedekind cuts on fraction codes. |
| `renormalization.anders`   | a renormalization flow. |
| `riemann.anders`           | the Riemann hypothesis as the critical-line formula and as a Π₀₁ sentence. |
| `schanuel.anders`          | Schanuel's conjecture corollaries, Kähler differential independence and rank bounds, and the constructive double-negation reduction pipeline. |
| `sigmaalg.anders`          | a ring of sets, a delta-ring, a sigma-ring, and an algebra of sets, derived from the sigma-algebra of predicates, with generation, preimages, and a nonnegative monotone measure. |
| `tensorarith.anders`       | arithmetic tensor geometry: shared-index cost calculus, equilateral triangle gap, two-error stability bounds, and field-trace dyadic regrouping. |
| `tensorspec.anders`        | Euclidean geometry in the asymptotic spectrum of tensors: Strassen spectral points, wire triangle inequality, cut-rank non-additivity obstruction, shared-label copying, and CAT(0) four-point bounds. |
| `thermo.anders`            | an equilibrium state, with energy, entropy, and temperature. |
| `topology.anders`          | propositions and sets in the next universe, as the language of general topology. |

## mathematics/categories

Category theory is the theory of composition: precategories, functors, natural transformations,
limits, monads, monoidal structure, and the higher carriers of bicategories, quasi-categories,
model categories, and dg-categories.

| Module                     | Description |
| -------------------------- | ----------- |
| `abelian.anders`           | zero objects and binary products and coproducts. |
| `adjunction.anders`        | adjunctions. |
| `arrow.anders`             | the arrow category, with the domain and codomain functors. |
| `bicategory.anders`        | objects, 1-cells, 2-cells, and identity 2-cells. |
| `cartesian.anders`         | cartesian closed categories: binary products and exponentials. |
| `cat.anders`               | the category of small precategories and functors. |
| `category.anders`          | categories and precategories. |
| `category1.anders`         | a large precategory: identities, composition, and hom-sets in the next universe. |
| `cobordism.anders`         | closed manifolds, bordisms, identities, and composition. |
| `complicial.anders`        | a simplicial set with a marking. |
| `comprehension.anders`     | comprehension categories. |
| `descent.anders`           | monads, Chevalley bifibrations, and descent. |
| `dgcat.anders`             | objects, graded homs, a differential, and composition. |
| `enriched.anders`          | an enriched category, an enriched functor, and an enriched transformation. |
| `equivalence.anders`       | strong equivalence and opposite equivalence. |
| `fibered.anders`           | fibred adjunctions, fibred sums, and fibred products. |
| `fibration.anders`         | cartesian and cocartesian morphisms, cloven fibrations, and the Grothendieck construction. |
| `functor.anders`           | functors and their composition. |
| `groupoid.anders`          | groupoids, as categories in which every arrow is an isomorphism. |
| `infinity_monoidal.anders` | objects, homs, a tensor, a unit, and a braiding 1-cell. |
| `kan.anders`               | left and right Kan extensions. |
| `limits.anders`            | initial and terminal objects, and pullbacks of cospan cones, in a small precategory and in a large one. |
| `modelcat.anders`          | objects, homs, weak equivalences, fibrations, and cofibrations. |
| `monoidal.anders`          | a monoidal category, a braiding, and a monoid object. |
| `natural.anders`           | natural transformations. |
| `quasicategory.anders`     | simplices, faces, and degeneracies. |
| `sip.anders`               | the structure identity principle. |
| `slice.anders`             | the coslice a/F and the slice, recovered as the coslice of the opposite. |
| `spt.anders`               | structure-preserving theorems for group homomorphisms. |
| `symmetric.anders`         | products, braidings, and symmetric monoidal data on a precategory. |
| `universal.anders`         | initial and terminal arrows. |
| `yoneda.anders`            | the Hom functor and the Yoneda map. |

## mathematics/cohomology

Cohomology assigns algebraic invariants to spaces, algebras, and stacks,
from cochain complexes and Eilenberg–MacLane cohomology through the six
functors to K-theory and differential characters.

| Module                     | Description |
| -------------------------- | ----------- |
| `anomaly.anders`           | a phase of a field and an endomap of that phase. |
| `bott.anders`              | Complex 2-fold and real 8-fold Bott periodicity, K^{p,q} functors, and loop spaces. |
| `brst.anders`              | BRST cohomology of a ℤ/2-graded algebra and the BV formalism. |
| `cellular.anders`          | cellular cohomology and a cohomology ring. |
| `chevalley.anders`         | Chevalley–Eilenberg cohomology. |
| `clifford.anders`          | Clifford algebras C^{p,q}, ℤ/2-grading, 8-fold periodicity, and the Atiyah–Bott–Shapiro map. |
| `cobordism.anders`         | a cobordism class of a manifold with boundary. |
| `cochain.anders`           | cochain complexes and differential graded algebras. |
| `crystalline.anders`       | infinitesimal thickenings and crystalline cohomology. |
| `derham.anders`            | the de Rham complex in the infinitesimal modality. |
| `derived.anders`           | projective and injective modules, resolutions, and derived functors. |
| `dgca.anders`              | a differential graded-commutative algebra: a differential graded algebra with the signed commutativity law. |
| `differential.anders`      | a differential character and its curvature. |
| `dolbeault.anders`         | bigraded forms with ∂ and ∂̄. |
| `eilenberg.anders`         | Eilenberg–MacLane cohomology, the Eilenberg–Steenrod interface. |
| `elliptic.anders`          | an elliptic curve with an endomorphism of its spectrum. |
| `equivariant.anders`       | cochains with an equivariance map for a group action. |
| `etale_cohom.anders`       | the étale site and étale sheaves. |
| `grassmann.anders`         | a Grassmann algebra: a differential graded-commutative algebra with zero differential. |
| `grothendieck.anders`      | Grothendieck group completion Gr(M) of a commutative monoid and its universal property. |
| `hochschild.anders`        | an algebra and its Hochschild cochains. |
| `hom_tensor.anders`        | Hom, tensor product, and the tensor-hom adjunction. |
| `hyper.anders`             | a hypercochain: an open cover, a complex, and a differential. |
| `k0.anders`                | Locally trivial vector bundles, projective modules, Whitney sum, K⁰(B), and K₀(R). |
| `karoubi.anders`           | Idempotent splitting, pseudo-abelian categories, Karoubi envelope, and Serre–Swan theorem. |
| `kato.anders`              | The Heart of Cohomology: derived functors, spectral sequences, and derived categories. |
| `ktheory.anders`           | Re-export hub for Grothendieck completion, K₀/K⁰, and the spectral table. |
| `mayer_vietoris.anders`    | the Mayer–Vietoris sequence of a pushout. |
| `modal.anders`             | modules modal for the infinitesimal, flat, and sharp modalities, and a precategory with a modal endofunctor. |
| `motivic.anders`           | a bidegree cohomology theory on functors of points: contravariant pullback, A¹-invariance, and the constant theory. |
| `operations.anders`        | cohomology operations, Steenrod squares, and the Bockstein. |
| `relative.anders`          | cochains of a pair of a space and a subspace. |
| `relneg.anders`            | Relative K(φ), 5-term exact sequence, K⁻¹(C), negative K⁻ⁿ, and cup-product. |
| `riemannroch.anders`       | Thom isomorphism, splitting principle, Adams ψᵏ, Hurwitz–Radon, Chern character, and Riemann–Roch. |
| `setfamily.anders`         | the six functors on families of sets. |
| `spectral.anders`          | 7-row algebraic spectral table, Bott coefficient rings KU and KO, and degree-zero group completion. |
| `stable.anders`            | spectra and the nine spectral sequences. |
| `supergeo.anders`          | supergeometry and the BRST cohomology of super-objects. |
| `twisted_cohom.anders`     | a local system. |
| `yoga.anders`              | the six-functor formalism. |
| `z_cohom.anders`           | cohomology with integer coefficients. |

## mathematics/geometry

Geometry is the theory of spaces with smooth, algebraic, metric, causal, or field structure,
from formal manifolds and Cartan geometry through synthetic differential geometry to gravity,
gauge theory, and the standard model.

| Module                     | Description |
| -------------------------- | ----------- |
| `bfgravity.anders`         | gravity as a BF theory. |
| `blackhole.anders`         | a black hole as a region of a generally relativistic spacetime, with that spacetime's point G-structure and Lorentz G-structure. |
| `bundle.anders`            | families and fibrations. |
| `cartan.anders`            | Cartan connections, differential forms, and Klein geometry. |
| `cinf.anders`              | a C∞-ring as a Kock–Lawvere ring, and the adjunction between jets and maps out of D. |
| `complex.anders`           | a complex manifold: an étale atlas whose legs intertwine almost complex structures, with holomorphic transitions. |
| `conformal.anders`         | a conformal class of formal-disc metrics: unit rescaling, the equivalence, and conformal maps. |
| `csinf.anders`             | the infinity Chern–Simons table: a symplectic pairing, a Poisson Lie algebroid, and a Courant Lie 2-algebroid. |
| `derham.anders`            | the de Rham complex and integration. |
| `diffeology.anders`        | a diffeological space: points and plots. |
| `difftop.anders`           | a Morse function. |
| `disc.anders`              | the infinitesimal disk, the neighbour relation, and the infinitesimal shape. |
| `etale.anders`             | étale maps. |
| `fieldtheory.anders`       | a field bundle and a local Lagrangian on its formal jet, with the covariant phase space as the critical locus of a supplied action. |
| `gauge.anders`             | the gauge dictionary: a connection, a 1-form potential, its curvature, gauge equivalence, and minimal coupling as parallel transport. |
| `general.anders`           | general relativity: the point G-structure with a Lorentz reduction, a time-oriented spacetime, and Einstein's equation as the critical locus of a supplied action. |
| `gut.anders`               | the nLab list of grand unified theories: SU(5), the D-series, the E-series with the question mark on E₇ and E₈, flipped SU(5), and the Pati–Salam product. |
| `higher.anders`            | a dg-manifold: a carrier, a graded-commutative algebra of functions whose differential squares to zero, a pointwise evaluation, and maps preserving cup product and evaluation. |
| `highergauge.anders`       | higher gauge theory of Maxwell type, a closed 1-form, and of Chern–Simons type, a flat connection whose extended Lagrangian is the infinity Chern–Simons table. |
| `instanton.anders`         | an instanton as a bundle with a Yang–Mills field, including the flat trivial connection. |
| `jet.anders`               | the formal jet comonad of a family, with counit, comultiplication, and prolongation. |
| `kaluzaklein.anders`       | Kaluza–Klein theory as gravity on a total space with a fiber connection. |
| `krein.anders`             | Krein spaces. |
| `lagrangian.anders`        | a Lagrangian on configurations and velocities, the chain rule, the critical locus of a supplied action, and a Hamiltonian system on a skew pairing. |
| `liegroup.anders`          | a Lie group: a group whose carrier carries a smooth atlas, with translations and conjugation as equivalences. |
| `lorentz.anders`           | a Lorentzian G-structure, and the reduction of a frame G-structure along a map of classifying spaces. |
| `manifold.anders`          | formal manifolds and G-structures. |
| `nisnevich.anders`         | Noetherian rings and schemes, elementary Nisnevich squares, and the sheaf condition on those squares. |
| `noncommutative.anders`    | a spectral triple. |
| `optics.anders`            | a ray, a wave, and propagation. |
| `orbifold.anders`          | an orbifold chart with a local group action. |
| `quantization.anders`      | a prequantum map from a classical carrier to a quantum carrier. |
| `riemannian.anders`        | a V-manifold with a symmetric pairing of formal discs, and the space forms of curvature 0, 1, and −1. |
| `sag.anders`               | synthetic algebraic geometry after Cherubini–Coquand–Hutzler: schemes are types, and sagFoundation packages locality, synthetic quasi-coherence, and Z-choice. |
| `scheme.anders`            | schemes as functors of points. |
| `sdg.anders`               | synthetic differential geometry after Kock, with the Kock–Lawvere axiom as data of a ring. |
| `smoothgrpd.anders`        | a smooth groupoid whose smoothness is the formal disc, and a smooth 2-groupoid. |
| `smoothmanifold.anders`    | a smooth chart, an étale span into a model and into the carrier, and a jointly surjective atlas. |
| `special.anders`           | special relativity: a Lorentz reduction together with the G-structure on the point, a time orientation, inertial maps of that framing, and an electromagnetic potential whose gauge does not change the field strength. |
| `standard.anders`          | the Standard Model: the U(1) photon, the SU(2) weak boson, the strong force as a transitive action on S⁵ with fiber SU(2), a naive product gauge group and an exact group with a sixth-power element, three fermion generations, a classical Higgs field, and the Kaluza–Klein, spectral, and string variations. |
| `string.anders`            | string theory on the nLab list: the worldsheet sigma-model, the critical models from the bosonic string through the five superstrings, M-theory, and the topological A- and B-models, with the shared brane table. |
| `supergravity.anders`      | supergravity on the nLab list: eleven dimensions down to two, the ten-dimensional split, the twelve-dimensional non-Lorentzian class, the spinning particle and the spinning string, a super-Cartan field on the point G-structure with a gravitino, and the heterotic and type II sigma-models on that field. |
| `symplectic.anders`        | a skew pairing of formal discs, with almost complex, Hermitian, and Kähler structure. |
| `synthdiff.anders`         | a synthetic differential infinity-groupoid: a smooth 2-groupoid whose source and target differentiate along the formal disc. |
| `tensor.anders`            | Schematic tensor networks over Vect(S) for a base scheme S = Spec(R). |
| `tqft.anders`              | topological field theory in the nLab list: a global assignment of bordisms to states, an extended theory with corners, the cobordism hypothesis as a map from dualizable objects, and the examples in dimensions 2, 3, and 4. |
| `variety.anders`           | Affine algebraic varieties, algebraically closed fields, and Nullstellensatz foundations. |
| `yangmills.anders`         | Yang–Mills theory: a gauge field, abelian curvature invariant under an exact shift, the critical locus of a supplied action, and an SU(n) theory packaged with a BSU tower. |
| `yves.anders`              | Lafont interaction combinators, HVM2/Bend calculus, and symmetric monoidal model. |

## mathematics/homotopy

Homotopy theory studies spaces through paths, spheres, cells, and spectra, together with colimits,
truncations, and the equivariant, rational, chromatic, directed, and A¹ variants.

| Module                     | Description |
| -------------------------- | ----------- |
| `KG1.anders`               | the Eilenberg–MacLane space K(G, 1). |
| `KGn.anders`               | Eilenberg–MacLane spaces K(G, n). |
| `RPn.anders`               | real projective space. |
| `S1.anders`                | the circle. |
| `S2.anders`                | the 2-sphere. |
| `S3.anders`                | the 3-sphere. |
| `Sn.anders`                | the n-sphere. |
| `Snw.anders`               | the n-sphere as a W-type. |
| `a1.anders`                | the affine line, elementary homotopies, and A¹-invariance. |
| `bsu.anders`               | the classifying spaces BSU and BSO. U(1) is the circle, with phase, multiplication, and integer winding. SU(2) is the 3-sphere. The fiber of BSU(n) → BSU(n+1) is a sphere, and at n = 2 that sphere is S⁵. |
| `chromatic.anders`         | a chromatic tower of spectra. |
| `coequalizer.anders`       | coequalizers. |
| `colim.anders`             | colimits. |
| `connectivity.anders`      | connectivity, with Blakers–Massey, Freudenthal, and Seifert–van Kampen as data. |
| `constcubes.anders`        | squares and the constant cubes of a path. |
| `cw.anders`                | CW complexes by cell attachment. |
| `directed.anders`          | a directed space, with reflexive and composable dipaths. |
| `discrete.anders`          | a directed graph with an opposite edge. |
| `equivariant.anders`       | a monoid acting on a space, with unit and associativity paths. |
| `fibsz.anders`             | Unstable and stable spherical fibrations as A∞-module bundles and the J-homomorphism. |
| `higher_groups.anders`     | higher groups and the long exact sequence as data. |
| `homotopy.anders`          | homotopy groups. |
| `hopf.anders`              | the Hopf fibration. |
| `hs.anders`                | the hub-and-spoke disk. |
| `hsw.anders`               | the hub-and-spoke higher inductive type through W-types and coequalizers. |
| `imaginaroid.anders`       | the Cayley–Dickson construction through imaginaroids. |
| `james.anders`             | the James construction. |
| `join.anders`              | the join. |
| `local.anders`             | Jardine's local homotopy theory. |
| `localic.anders`           | a locale: opens, inclusion, and a meet. |
| `localization.anders`      | localization and fracture squares as data. |
| `loop.anders`              | loop spaces of pointed types. |
| `padic.anders`             | a space with a tower of approximations. |
| `parameterized.anders`     | an ex-space: a base, a fiber, and a section. |
| `persistent.anders`        | a persistence module, levels indexed by the natural numbers. |
| `proper.anders`            | a proper map, sending compact subspaces to compact subspaces. |
| `pullback.anders`          | homotopy pullbacks and homotopy fibers. |
| `pushout.anders`           | homotopy pushouts. |
| `quotient.anders`          | quotients. |
| `quotient2.anders`         | 2-quotients and bigons. |
| `rational.anders`          | a Sullivan algebra: generators, a product, and a differential. |
| `setquot.anders`           | set quotients. |
| `simplicial.anders`        | simplicial sets, horns, and Kan complexes. |
| `smash.anders`             | the smash product. |
| `specsz.anders`            | ℤ-indexed sphere spectra 𝕊^z, suspension/desuspension shifts, and negative spheres. |
| `spin.anders`              | successive lifts of a frame through spin, string, and fivebrane. |
| `suspension.anders`        | suspension. |
| `truncation.anders`        | truncation. |
| `tspectra.anders`          | T-spectra in the sense of Jardine. |
| `wedge.anders`             | the wedge sum. |

## mathematics/topoi

A topos supports logic and sheaves. The modules run from a coverage and a Grothendieck topology
through an elementary topos and a Grothendieck topos, then cohesive and (∞,1)-toposes, with coverings,
smooth sets, and the étale topos of a scheme.

| Module                     | Description |
| -------------------------- | ----------- |
| `brouwer.anders`           | retractions and the shape of a type, as the setting of Brouwer's theorem. |
| `cohesive.anders`          | a cohesive system and a differential-cohesive system. |
| `covering.anders`          | covering spaces and path lifting. |
| `elementary.anders`        | a finitely complete cartesian closed category with a subobject classifier, and the topos of sets. |
| `etale_topos.anders`       | formally étale ring homomorphisms and the étale topos of a scheme. |
| `grothendieck.anders`      | a category equivalent to the sheaves of sets on a small site, with a chosen inverse on objects. |
| `higher.anders`            | object classifiers and descent for an (∞,1)-topos. |
| `pythagor.anders`          | the classifying toposes of the Pythagorean interpretations. |
| `sheaf.anders`             | a coverage, and a sheaf for which every matching family has a unique amalgamation. |
| `site.anders`              | a sieve and a Grothendieck topology, including the indiscrete topology. |
| `smoothset.anders`         | a smooth set: sets of probes, restriction, smooth maps, the terminal object and componentwise products, discrete smooth sets, and the discrete smooth groupoid of each probe. |

## spheres/chromatic

Хроматична теорія.


| Module                     | Description |
| -------------------------- | ----------- |
| `Tn.anders`                | T(n)-localization, v_n-self-maps, and the Burklund–Hahn–Levy–Schlank refutation of Ravenel's Telescope Conjecture. |
| `cyclotomic.anders`        | Cyclotomic structures on THH(BP⟨n⟩) and Hahn–Wilson's proof of redshift for BP⟨n⟩. |
| `descent.anders`           | Rognes Galois extensions of ring spectra and descent for T(n)-local algebraic K-theory. |
| `equi.anders`              | Balmer spectrum of compact genuine G-spectra and equivariant chromatic blueshift. |
| `height.anders`            | One-dimensional formal group laws, Lubin–Tate universal deformations, and Morava E-theory E_n. |
| `nilpotence.anders`        | Devinatz–Hopkins–Smith nilpotence theorem, thick subcategory classification, and v_n-periodicity. |
| `redshift.anders`          | Chromatic redshift conjecture, K(BP⟨n⟩), and height shift by +1 in T(n)-local K-theory. |

## spheres/comb

Wu / Bartholdi лінія.


| Module                     | Description |
| -------------------------- | ----------- |
| `bartholdi.anders`         | Bartholdi–Mikhailov filtrations on free groups and Lie rings detecting homotopy groups of spheres. |
| `braids.anders`            | Brunnian braids Brunn_n(S²) and the Berrick–Cohen–Wong–Wu exact sequence. |
| `derived.anders`           | Dold–Puppe derived functors L_i F of non-additive functors on abelian groups. |
| `dimension.anders`         | Magnus–Jennings dimension subgroups D_n(G) and the Fox subgroup problem. |
| `nontrivial.anders`        | Combinatorial proof of the nontriviality of higher homotopy groups of S². |
| `patterns.anders`          | Mikhailov–Wu homotopy patterns in combinatorial group theory. |
| `wu.anders`                | Wu’s combinatorial formula for π_n(S²) via centers of quotients of free groups. |

## spheres/comp


| Module                     | Description |
| -------------------------- | ----------- |
| `exotic.anders`            | Group Θ_n of homotopy spheres, bP_{n+1}, and Milnor's 28 smooth structures on S⁷. |
| `jhom.anders`              | Stable homotopy groups of spheres π_n^s, Serre finiteness, and the J-homomorphism. |
| `machine.anders`           | Algorithmic computation of Ext_{BP_*BP} and Adams–Novikov E₂-pages. |
| `mervaire.anders`          | Hill–Hopkins–Ravenel solution of the Kervaire invariant one problem. |
| `toda.anders`              | Secondary and higher Toda brackets ⟨α, β, γ⟩ in homotopy theory. |
| `unstable.anders`          | Unstable homotopy groups π_{n+k}(S^n), Freudenthal suspension, and the James–Toda EHP sequence. |

## spheres/eq

Еквіваріантна спектральна теорія.


| Module                     | Description |
| -------------------------- | ----------- |
| `genuine.anders`           | Genuine G-spectra, orthogonal G-spectra, and fixed-point functors. |
| `geometric.anders`         | Geometric fixed points Φ^G X, isotropy separation, and monoidal preservation. |
| `keq.anders`               | Equivariant topological K-theory K_G(X) and the Atiyah–Segal completion theorem. |
| `mackey.anders`            | Dress Mackey functors and Barwick’s spectral Mackey functors. |
| `rog.anders`               | RO(G)-graded equivariant cohomology E_G^V(X) and representation spheres S^V. |
| `tambara.anders`           | Tambara functors with multiplicative norms N_H^G and E_∞-G-ring spectra. |

## spheres/higher

∞-категорії, вища алгебра.


| Module                     | Description |
| -------------------------- | ----------- |
| `cobordism.anders`         | Baez–Dolan cobordism hypothesis and classification of extended framed TQFTs. |
| `derived.anders`           | Spectral algebraic geometry and derived stacks over connective E_∞-rings. |
| `factorization.anders`     | Factorization homology ∫_M A of E_n-algebras over framed n-manifolds. |
| `infty.anders`             | Quasicategories, Joyal model structure, and Lurie's Higher Topos Theory. |
| `lurie.anders`             | E_∞-ring spectra and module categories Mod_R in Lurie's Higher Algebra. |
| `operads.anders`           | Goodwillie's calculus of homotopy functors and the Taylor tower P_n F. |
| `spectra.anders`           | Stable ∞-categories, exact triangles, and the stabilization functor Sp(C). |

## spheres/k

Топологічна К-Теорія.


| Module                     | Description |
| -------------------------- | ----------- |
| `filtered.anders`          | Grayson’s weight filtration on algebraic K-theory and the motivic spectral sequence. |
| `hermitian.anders`         | Hermitian K-theory, Grothendieck–Witt spectrum GW(R), and Poincaré ∞-categories. |
| `motivic.anders`           | Motivic algebraic K-theory spectrum KGL and Hermitian K-theory spectrum KQ. |
| `negative.anders`          | Bass negative K-theory K_{-n}(R), the Bass fundamental theorem, and Schlichting’s theorem. |
| `spectra.anders`           | Algebraic K-theory K(R) of A_∞ and E_∞ ring spectra. |
| `stacks.anders`            | Algebraic K-theory and coherent G-theory of quotient and algebraic stacks. |
| `waldhausen.anders`        | Waldhausen categories with cofibrations and weak equivalences, S•C, and K-theory of spaces. |

## spheres/motivic

Мотивні гомотопії.


| Module                     | Description |
| -------------------------- | ----------- |
| `A1.anders`                | Morel–Voevodsky A¹-homotopy theory of schemes and bigraded motivic spheres S^{p,q}. |
| `adams.anders`             | Dugger–Isaksen motivic Adams spectral sequence converging to π_{s,w}(S_ℂ). |
| `ctau.anders`              | Gheorghe–Wang–Xu equivalence between Cτ-modules and the algebraic Novikov spectral sequence. |
| `fields.anders`            | Milnor–Witt K-theory K_*^{MW}(F) and Morel's theorem π_{0,0}(S_F) ≃ GW(F). |
| `mmf.anders`               | Motivic modular forms mmf and topological modular forms tmf. |
| `slices.anders`            | Voevodsky's slice filtration f_q E, slices s_q E, and first motivic stems. |
| `stems.anders`             | Isaksen–Wang–Xu computation of stable homotopy groups of spheres up to stem 90. |

## spheres/trace

Сліди.


| Module                     | Description |
| -------------------------- | ----------- |
| `KH.anders`                | Weibel's homotopy algebraic K-theory KH(R), A¹-invariance, and cdh-descent. |
| `TC.anders`                | Topological cyclic homology TC(R), Bökstedt trace, and the Dundas–Goodwillie–McCarthy theorem. |
| `THH.anders`               | Topological Hochschild homology THH(R) and Nikolaus–Scholze cyclotomic spectra. |
| `equivariant.anders`       | Real topological Hochschild homology THR, TCR, and the real cyclotomic trace. |
| `ku.anders`                | Ausoni–Rognes computation of THH(ku), TC(ku), and K(ku). |
| `perfectoid.anders`        | Scholze's perfectoid rings, tilting equivalence R ↦ R^♭, and Fontaine's period ring A_inf. |
| `redshift.anders`          | Lichtenbaum–Quillen conjecture and Land–Mathew–Meier–Tamme purity for L_{T(n)} K(R). |
| `syntomic.anders`          | Bhatt–Morrow–Scholze syntomic cohomology Z_p(i) and the motivic filtration on TC. |

## stacks/cohomology

Cohomology of schemes records sheaf, coherent, étale, crystalline, pro-étale,
de Rham, Hodge, syntomic, ℓ-adic, rigid, and Weil invariants.

| Module                     | Description |
| -------------------------- | ----------- |
| `basechange.anders`        | proper base change and compactly supported pushforward as data. |
| `coherent.anders`          | coherent cohomology and Serre vanishing as data. |
| `crystalline.anders`       | divided powers and the crystalline site. |
| `derham.anders`            | the algebraic de Rham complex and the Hodge filtration. |
| `etale.anders`             | étale morphisms and the small étale site of a scheme. |
| `filtration.anders`        | connection pairings, Griffiths transversality of jet filtrations, and uniqueness of Tate mixed Hodge splittings. |
| `fundamental.anders`       | the étale fundamental group. |
| `hodge.anders`             | a Hodge filtration and complex conjugation. |
| `ladic.anders`             | ℓ-adic coefficients. |
| `period.anders`            | 2×2 1-motive period matrices, the Gauss–Manin connection, and Hodge–Tate period relations. |
| `pro_etale.anders`         | the pro-étale topology and continuous cohomology. |
| `rigid.anders`             | rigid coefficients and restriction. |
| `sheaf.anders`             | abelian sheaves and the Čech complex. |
| `syntomic.anders`          | syntomic coefficients. |
| `weil.anders`              | the axioms of a Weil cohomology. |

## stacks/commutative

Commutative algebra is the theory of rings and their ideals, from localization,
dimension, and differentials through Galois theory to almost rings, Witt vectors, and p-divisible groups.

| Module                     | Description |
| -------------------------- | ----------- |
| `almost.anders`            | an almost ring, a ring with an ideal of almost-zero elements. |
| `differentials.anders`     | derivations and Kähler differentials. |
| `dualizing.anders`         | dualizing modules. |
| `f1.anders`                | a scheme over the field with one element, as a combinatorial carrier. |
| `flatness.anders`          | faithfully flat algebras. |
| `galois.anders`            | Galois extensions and the Brauer group. |
| `henselian.anders`         | Henselian and strictly Henselian local rings. |
| `ideal.anders`             | Constructive commutative algebra backing schanuel.pdf Lemmas 5.1-5.2: |
| `local_ring.anders`        | units in a commutative ring, the sum criterion for a local ring, and a local homomorphism. |
| `localization.anders`      | multiplicative sets, localization, the maximal-ideal form of a local ring, and flat modules. |
| `noetherian.anders`        | Noetherian and Artinian rings, and Krull dimension. |
| `padic.anders`             | 2-adic arithmetic, inverse limits, Kummer image algebra, and the concrete ℤ₂ = lim ℤ/2^j ℤ bit-tower. |
| `pdivisible.anders`        | a p-divisible group, as a tower of levels. |
| `powers.anders`            | divided-power ideals. |
| `regular.anders`           | regular sequences, depth, and Cohen–Macaulay rings. |
| `rig.anders`               | Tate algebras and affinoid algebras. |
| `spectrum.anders`          | the prime spectrum and the Zariski topology. |
| `square_zero.anders`       | a square-zero ideal and the unique-lifting property of a formally étale ring map. |
| `valuation.anders`         | valuation rings, discrete valuation rings, and completion. |
| `witt.anders`              | Witt vectors, with ghost components and Verschiebung. |

## stacks/deformations

Deformation theory studies how a geometric object moves in a family: square-zero thickenings,
predeformations, Schlessinger's conditions, obstructions, Artin approximation, and derived thickenings.

| Module                     | Description |
| -------------------------- | ----------- |
| `artin.anders`             | formal objects and Artin algebraization as data. |
| `derived_def.anders`       | a classical point, its derived thickenings, and an obstruction map. |
| `obstructions.anders`      | obstruction theories for lifts of modules. |
| `predeformation.anders`    | Artinian local algebras and predeformation functors. |
| `schlessinger.anders`      | Schlessinger's conditions and versal hulls as data. |
| `thickenings.anders`       | square-zero extensions. |

## stacks/derived

Derived geometry replaces rings by complexes and spectra: shifts, cones, the derived category,
perfect complexes, the cotangent complex, derived varieties, spectral rings, and mirror pairs.

| Module                     | Description |
| -------------------------- | ----------- |
| `abelian.anders`           | short exact sequences and the snake lemma as data. |
| `cat.anders`               | the derived category as roofs of quasi-isomorphisms. |
| `complexes.anders`         | homotopies of cochain maps and mapping cones. |
| `cotangent.anders`         | the naive cotangent complex. |
| `dg_scheme.anders`         | a dg-scheme: a scheme with a differential graded-commutative algebra of functions surjecting onto the degree-zero cocycles. |
| `duality.anders`           | dualizing complexes and Grothendieck–Serre duality as data. |
| `mirror.anders`            | a mirror pair, comparing a Fukaya carrier with a derived carrier. |
| `perfect.anders`           | perfect complexes and K-injective complexes. |
| `qcoh.anders`              | the derived category of quasi-coherent sheaves. |
| `spectral.anders`          | a spectral ring. |
| `triangulated.anders`      | triangulated categories and exact functors. |
| `variety.anders`           | simplicial commutative rings and derived intersections. |

## stacks/schemes

Scheme theory is the geometry of rings: affine and projective schemes, morphisms, divisors,
blow-ups, formal schemes, group schemes, and ind-schemes.

| Module                     | Description |
| -------------------------- | ----------- |
| `affine.anders`            | affine schemes and the Spec/Γ adjunction. |
| `blowup.anders`            | blow-ups and the exceptional divisor. |
| `divisors.anders`          | invertible sheaves and Cartier divisors. |
| `formal.anders`            | formal schemes and the theorem on formal functions as data. |
| `group.anders`             | group schemes and the additive and multiplicative groups. |
| `indscheme.anders`         | an ind-scheme, as a tower of schemes. |
| `limits.anders`            | filtered limits of rings and schemes. |
| `morphisms.anders`         | closed immersions, separated morphisms, and finite morphisms. |
| `proj.anders`              | graded rings and projective space. |
| `rr.anders`                | The Riemann–Roch theorem for smooth projective curves, Hirzebruch–RR, and Grothendieck–RR. |
| `schemes.anders`           | glueing of schemes and the valuative criteria. |

## stacks/sites

A site is a category with coverings. The modules run from a pretopology through the Zariski,
étale, smooth, fppf, and fpqc topologies to sheaves, modules, and stacks in groupoids.
The Nisnevich site lives with geometry.

| Module                     | Description |
| -------------------------- | ----------- |
| `effective.anders`         | effective faithfully flat descent for modules. |
| `etale.anders`             | the étale site. |
| `fppf.anders`              | the fppf site. |
| `fpqc.anders`              | fpqc covers and faithfully flat descent. |
| `gerbe.anders`             | categories fibered in groupoids, stacks, and gerbes. |
| `gluing.anders`            | Artin gluing of toposes. |
| `grothendieck.anders`      | Grothendieck pretopologies. |
| `hypercover.anders`        | Čech nerves and hypercovers. |
| `modules.anders`           | ringed sites and sheaves of modules. |
| `sheafification.anders`    | sheafification and points of a site. |
| `smooth.anders`            | the smooth site. |
| `topoi.anders`             | geometric morphisms and locally ringed sites. |
| `zariski.anders`           | the Zariski site. |

## stacks/spaces

Algebraic spaces and algebraic stacks are the quotients of schemes by étale and smooth groupoids,
together with their morphisms, sheaves, and moduli.

| Module                     | Description |
| -------------------------- | ----------- |
| `adequate.anders`          | quasi-coherent modules on an algebraic stack. |
| `artin.anders`             | Artin's representability axioms. |
| `dm.anders`                | a Deligne–Mumford atlas. |
| `groupoids.anders`         | groupoid schemes and equivalence relations. |
| `moduli.anders`            | quotient stacks and coarse moduli spaces. |
| `quot.anders`              | Quot, Hilbert, and Grassmann functors. |
| `spaces.anders`            | Étale equivalence relations, algebraic spaces, morphisms, separatedness, and decent spaces. |
| `stacks.anders`            | algebraic stacks and a Deligne–Mumford atlas as data. |

## stacks/varieties

A variety is an integral scheme of finite type over a field.
The modules add curves, surfaces, cycles, abelian varieties, and arithmetic.

| Module                     | Description |
| -------------------------- | ----------- |
| `abelian_var.anders`       | an abelian variety as a commutative group of points. |
| `arithmetic.anders`        | adèles, cyclotomic extensions, and Drinfeld modules. |
| `chow.anders`              | algebraic cycles and Chow groups. |
| `curves.anders`            | algebraic curves, genus, and stable curves. |
| `residue.anders`           | formal Laurent series, simple-pole residues, and Rosenlicht's residue vanishing argument. |
| `resolution.anders`        | resolution of surface singularities. |
| `schanuel.anders`          | Modal-HTS & Stacks bridge connecting Schanuel/Monodromy to Stacks Kähler differentials, ℓ-adic cohomology (via concrete ℤ₂), Hodge filtrations, algebraic de Rham complexes, and SDG Kock–Lawvere derivations. |
| `semistable.anders`        | semistable reduction. |
| `surfaces.anders`          | algebraic surfaces and the intersection form. |
| `varieties.anders`         | varieties over a field and their function fields. |
