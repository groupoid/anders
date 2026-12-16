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

- `book.anders` — imports every library module once into one context.

## foundations/logic

Logic is the theory of propositions, proofs, and the languages that state them:
Hilbert systems, constructive sets, the internal language, and the encodings of classical principles.

- `foundations/logic/systems.anders` — Hilbert-style deductive systems for propositional logic.
- `foundations/logic/hlyvenko.anders` — the double-negation translation between intuitionistic and classical propositional logic.
- `foundations/logic/favonia.anders` — transport, coercion, and congruence, and a nonduality encoding.
- `foundations/logic/kraus.anders` — categories with families as an internal model of type theory.
- `foundations/logic/awodey.anders` — an impredicative encoding of inductive types.
- `foundations/logic/mipham.anders` — ten unit types naming the stages of Mipham's formal philosophy.
- `foundations/logic/sentence.anders` — two sentence codes, a sentence and its negation, with negation an involution.
- `foundations/logic/set_theory.anders` — Aczel's iterative hierarchy as constructive set theory.
- `foundations/logic/classical.anders` — excluded middle as a type, and a choice function on a relation.
- `foundations/logic/constructive.anders` — a Bishop set.
- `foundations/logic/internal.anders` — the Mitchell–Bénabou language of an elementary topos.
- `foundations/logic/ch.anders` — a port of the Flypitch encoding of the continuum hypothesis.
- `foundations/logic/rh.anders` — an encoding of the Nielsen–Semita text of the Riemann hypothesis.

## foundations/mltt

Martin-Löf type theory is the theory of types and terms: empty and unit types, products, sums, numbers,
finite collections, and a syntax of the theory.

- `foundations/mltt/proto.anders` — negation and composition of functions.
- `foundations/mltt/pi.anders` — dependent products.
- `foundations/mltt/sigma.anders` — dependent sums.
- `foundations/mltt/inductive.anders` — induction for the empty type and the unit type.
- `foundations/mltt/bool.anders` — booleans.
- `foundations/mltt/either.anders` — coproducts.
- `foundations/mltt/nat.anders` — natural numbers.
- `foundations/mltt/stream.anders` — a stream, a function from the natural numbers, with head, tail, cons, and bisimilarity.
- `foundations/mltt/natw.anders` — homotopy natural numbers.
- `foundations/mltt/fin.anders` — finite sets.
- `foundations/mltt/list.anders` — lists.
- `foundations/mltt/vec.anders` — vectors.
- `foundations/mltt/maybe.anders` — the option type.
- `foundations/mltt/linear.anders` — linear implication.
- `foundations/mltt/lambda.anders` — a tagged syntax of variables, universes, products, abstractions, and applications.
- `foundations/mltt/mltt.anders` — a reality check of paths, identity, and the dependent product.
- `foundations/mltt/observational.anders` — observational equality.

## foundations/univalent

Univalent foundations takes identity to be a path and cuts propositions, sets, and equivalences out of paths.

- `foundations/univalent/path.anders` — path types.
- `foundations/univalent/equiv.anders` — equivalences.
- `foundations/univalent/iso.anders` — isomorphisms.
- `foundations/univalent/extensionality.anders` — function extensionality.
- `foundations/univalent/prop.anders` — propositions.
- `foundations/univalent/hedberg.anders` — stability and discreteness, and the sets they determine.
- `foundations/univalent/cartesian.anders` — coercion along the endpoints of the interval.

## foundations/modal

A modality is an operator on types, with the flat, sharp, infinitesimal, shape, reduction, rheonomy,
and twisted operators, and the modal dependent product of simplicial type theory.

- `foundations/modal/modality.anders` — a modality.
- `foundations/modal/flat.anders` — the flat modality.
- `foundations/modal/sharp.anders` — the sharp modality.
- `foundations/modal/infinitesimal.anders` — the infinitesimal modality ℑ, coreduction, and the de Rham stack.
- `foundations/modal/shape.anders` — the shape modality, with unit and multiplication.
- `foundations/modal/reduction.anders` — reduction and the infinitesimal-flat modality, the two operators adjoining ℑ.
- `foundations/modal/rheonomy.anders` — the fermionic, bosonic, and rheonomy operators.
- `foundations/modal/twisted.anders` — the twisted modality.
- `foundations/modal/stt.anders` — the modal dependent product of simplicial type theory.

## mathematics/algebra

Algebra is the theory of operations and equations, from monoids, groups, and rings through Hopf,
Lie, and universal algebra to representations, operads, and higher rings.

- `mathematics/algebra/group.anders` — monoids, groups, and abelian groups.
- `mathematics/algebra/subgroup.anders` — subgroups, normal subgroups, and factor groups.
- `mathematics/algebra/ring.anders` — rings, ideals, and modules.
- `mathematics/algebra/field.anders` — integral domains, division rings, and fields.
- `mathematics/algebra/int.anders` — integers.
- `mathematics/algebra/order.anders` — ordered commutative rings.
- `mathematics/algebra/linear.anders` — vector spaces and linear maps.
- `mathematics/algebra/ualgebra.anders` — Birkhoff signatures and their algebras.
- `mathematics/algebra/hopfalg.anders` — Hopf algebras and convolution.
- `mathematics/algebra/lie.anders` — Lie algebras and Leibniz algebras.
- `mathematics/algebra/super.anders` — ℤ/2-graded modules and superalgebras.
- `mathematics/algebra/susy.anders` — supersymmetry of one supercharge: a unital operator algebra over a scalar with square equal to −1, Witten parity, the extended charge, the N = 2, 3, 4 records, transport of eigenvectors, and the concurrence predicate.
- `mathematics/algebra/homology.anders` — kernels, images, and the homology of group homomorphisms.
- `mathematics/algebra/representation.anders` — a monoid acting on a carrier, with unit and associativity paths.
- `mathematics/algebra/operad.anders` — non-symmetric operads of positive arity, with partial composition, the terminal operad, and algebras over it.
- `mathematics/algebra/linfty.anders` — ℕ-graded L∞-algebras: a differential, a binary bracket, and a ternary bracket with the degree-zero homotopy Jacobi identity.
- `mathematics/algebra/einfinity.anders` — a monoid whose higher homotopies are further data.
- `mathematics/algebra/pythagor.anders` — the irrationality of √p and the categories underlying the Pythagorean interpretations.
- `mathematics/algebra/char0.anders` — characteristic-zero fields, integer embeddings, and ℤ-linear combinations.
- `mathematics/algebra/poly.anders` — multivariate integer polynomials, algebraic independence, double-negation stability, and two-variable elimination lemmas.
- `mathematics/algebra/transcendence.anders` — transcendence degree lower bounds via injective algebraic-independence witnesses.
- `mathematics/algebra/expfield.anders` — exponential fields, exponential graphs, and the statement of Schanuel's conjecture.
- `mathematics/algebra/deriv.anders` — derivations over a field, universal Kähler differentials Ω¹_{F/ℚ}, and the univariate polynomial chain rule.
- `mathematics/algebra/rat.anders` — formal rationals over a characteristic-zero field, derivation vanishing on ℚ, and the equivalence of ℤ- and ℚ-linear independence.
- `mathematics/algebra/affine.anders` — the affine group M_s = 𝔾_m ⋉ 𝔾_a^s, Kummer subgroups, and Sah's cocycle identity.
- `mathematics/algebra/linind.anders` — linear independence over a field, dual functional prescribing, Steinitz exchange, and finite-dimensional rank bounds.
- `mathematics/algebra/padic.anders` — 2-adic arithmetic, inverse limits, Kummer image algebra, and the concrete ℤ₂ = lim ℤ/2^j ℤ bit-tower.
- `mathematics/algebra/jet.anders` — binomial jet-space counting, the constructive least number principle, and Section 5.1/7 asymptotic bounds.
- `mathematics/algebra/filtration.anders` — connection pairings, Griffiths transversality of jet filtrations, and uniqueness of Tate mixed Hodge splittings.
- `mathematics/algebra/valuation.anders` — discrete vanishing orders on formal power series and multiplicative injectivity modulo high order.
- `mathematics/algebra/algebra.anders` — the aggregator of the basic algebraic modules.

## mathematics/analysis

Analysis is the theory of limits, measure, operators, and quantum systems,
from general topology and the real line through distributions and Hilbert
space to quantum mechanics and field theory.

- `mathematics/analysis/topology.anders` — propositions and sets in the next universe, as the language of general topology.
- `mathematics/analysis/borel.anders` — Borel sets and σ-algebras generated by a family.
- `mathematics/analysis/sigmaalg.anders` — a ring of sets, a delta-ring, a sigma-ring, and an algebra of sets, derived from the sigma-algebra of predicates, with generation, preimages, and a nonnegative monotone measure.
- `mathematics/analysis/real.anders` — the Escardó–Simpson interval object, the real line as a quotient of dyadic scalings with laws on representatives, a midpoint integral, and the HoTT Book Cauchy reals and Dedekind cuts on fraction codes.
- `mathematics/analysis/complex.anders` — complex analysis.
- `mathematics/analysis/laurent.anders` — an ordered metric line and its Laurent analogues.
- `mathematics/analysis/distribution.anders` — distributions in the sense of Schwartz.
- `mathematics/analysis/hilbert.anders` — Hilbert space and inner product spaces.
- `mathematics/analysis/l2.anders` — L² spaces.
- `mathematics/analysis/fredholm.anders` — normed spaces, the Bochner integral, and Fredholm operators.
- `mathematics/analysis/riemann.anders` — the Riemann hypothesis as the critical-line formula and as a Π₀₁ sentence.
- `mathematics/analysis/probability.anders` — a probability space.
- `mathematics/analysis/nonstandard.anders` — a hyperreal line.
- `mathematics/analysis/operator.anders` — C*-algebras over a scalar involution, with positivity, star ideals, the B*-identity, states, and unital representations. GNS and Gelfand–Naimark are interfaces.
- `mathematics/analysis/fourier.anders` — a Fourier pair.
- `mathematics/analysis/quantum.anders` — a quantum system: an inner product space and observables acting on its carrier.
- `mathematics/analysis/qinfo.anders` — a quantum channel between two quantum systems.
- `mathematics/analysis/bell.anders` — a Bell experiment: settings, observables, and a scalar correlation.
- `mathematics/analysis/kochenspecker.anders` — a valuation of the observables of a quantum system.
- `mathematics/analysis/gleason.anders` — a measure on the observables of a quantum system.
- `mathematics/analysis/aqft.anders` — a net of local algebras.
- `mathematics/analysis/renormalization.anders` — a renormalization flow.
- `mathematics/analysis/pathintegral.anders` — an amplitude of histories.
- `mathematics/analysis/integrable.anders` — commuting flows.
- `mathematics/analysis/thermo.anders` — an equilibrium state, with energy, entropy, and temperature.
- `mathematics/analysis/cexp.anders` — formal exponential power series, the Cauchy product Leibniz rule and exponential homomorphism, complex exponential fields, and integer exponential laws.
- `mathematics/analysis/residue.anders` — formal Laurent series, simple-pole residues, and Rosenlicht's residue vanishing argument.
- `mathematics/analysis/period.anders` — 2×2 1-motive period matrices, the Gauss–Manin connection, and Hodge–Tate period relations.
- `mathematics/analysis/monodromy.anders` — wire size calculus, flag-state size formulas with Hodge symmetry, the density test, Smith normal form codimension bounds, and Section 7 monodromy reductions.
- `mathematics/analysis/tensorarith.anders` — arithmetic tensor geometry: shared-index cost calculus, equilateral triangle gap, two-error stability bounds, and field-trace dyadic regrouping.
- `mathematics/analysis/adelic.anders` — adelic comparison for tensors and Hodge filtrations: weighted expected gap identity, filtration displacement metric, and simultaneous selection via union bound.
- `mathematics/analysis/tensorspec.anders` — Euclidean geometry in the asymptotic spectrum of tensors: Strassen spectral points, wire triangle inequality, cut-rank non-additivity obstruction, shared-label copying, and CAT(0) four-point bounds.
- `mathematics/analysis/schanuel.anders` — Schanuel's conjecture corollaries, Kähler differential independence and rank bounds, and the constructive double-negation reduction pipeline.
- `mathematics/analysis/schanuel_stacks.anders` — Modal-HTS & Stacks bridge connecting Schanuel/Monodromy to Stacks Kähler differentials, ℓ-adic cohomology (via concrete ℤ₂), Hodge filtrations, algebraic de Rham complexes, and SDG Kock–Lawvere derivations.

## mathematics/categories

Category theory is the theory of composition: precategories, functors, natural transformations,
limits, monads, monoidal structure, and the higher carriers of bicategories, quasi-categories,
model categories, and dg-categories.

- `mathematics/categories/category.anders` — categories and precategories.
- `mathematics/categories/category1.anders` — a large precategory: identities, composition, and hom-sets in the next universe.
- `mathematics/categories/functor.anders` — functors and their composition.
- `mathematics/categories/natural.anders` — natural transformations.
- `mathematics/categories/cat.anders` — the category of small precategories and functors.
- `mathematics/categories/groupoid.anders` — groupoids, as categories in which every arrow is an isomorphism.
- `mathematics/categories/equivalence.anders` — strong equivalence and opposite equivalence.
- `mathematics/categories/yoneda.anders` — the Hom functor and the Yoneda map.
- `mathematics/categories/adjunction.anders` — adjunctions.
- `mathematics/categories/universal.anders` — initial and terminal arrows.
- `mathematics/categories/limits.anders` — initial and terminal objects, and pullbacks of cospan cones, in a small precategory and in a large one.
- `mathematics/categories/slice.anders` — the coslice a/F and the slice, recovered as the coslice of the opposite.
- `mathematics/categories/arrow.anders` — the arrow category, with the domain and codomain functors.
- `mathematics/categories/cartesian.anders` — cartesian closed categories: binary products and exponentials.
- `mathematics/categories/symmetric.anders` — products, braidings, and symmetric monoidal data on a precategory.
- `mathematics/categories/monoidal.anders` — a monoidal category, a braiding, and a monoid object.
- `mathematics/categories/enriched.anders` — an enriched category, an enriched functor, and an enriched transformation.
- `mathematics/categories/abelian.anders` — zero objects and binary products and coproducts.
- `mathematics/categories/kan.anders` — left and right Kan extensions.
- `mathematics/categories/fibered.anders` — fibred adjunctions, fibred sums, and fibred products.
- `mathematics/categories/fibration.anders` — cartesian and cocartesian morphisms, cloven fibrations, and the Grothendieck construction.
- `mathematics/categories/comprehension.anders` — comprehension categories.
- `mathematics/categories/descent.anders` — monads, Chevalley bifibrations, and descent.
- `mathematics/categories/sip.anders` — the structure identity principle.
- `mathematics/categories/spt.anders` — structure-preserving theorems for group homomorphisms.
- `mathematics/categories/bicategory.anders` — objects, 1-cells, 2-cells, and identity 2-cells.
- `mathematics/categories/quasicategory.anders` — simplices, faces, and degeneracies.
- `mathematics/categories/complicial.anders` — a simplicial set with a marking.
- `mathematics/categories/modelcat.anders` — objects, homs, weak equivalences, fibrations, and cofibrations.
- `mathematics/categories/infinity_monoidal.anders` — objects, homs, a tensor, a unit, and a braiding 1-cell.
- `mathematics/categories/dgcat.anders` — objects, graded homs, a differential, and composition.
- `mathematics/categories/cobordism.anders` — closed manifolds, bordisms, identities, and composition.

## mathematics/topoi

A topos supports logic and sheaves. The modules run from a coverage and a Grothendieck topology
through an elementary topos and a Grothendieck topos, then cohesive and (∞,1)-toposes, with coverings,
smooth sets, and the étale topos of a scheme.

- `mathematics/topoi/sheaf.anders` — a coverage, and a sheaf for which every matching family has a unique amalgamation.
- `mathematics/topoi/site.anders` — a sieve and a Grothendieck topology, including the indiscrete topology.
- `mathematics/topoi/elementary.anders` — a finitely complete cartesian closed category with a subobject classifier, and the topos of sets.
- `mathematics/topoi/grothendieck.anders` — a category equivalent to the sheaves of sets on a small site, with a chosen inverse on objects.
- `mathematics/topoi/cohesive.anders` — a cohesive system and a differential-cohesive system.
- `mathematics/topoi/smoothset.anders` — a smooth set: sets of probes, restriction, smooth maps, the terminal object and componentwise products, discrete smooth sets, and the discrete smooth groupoid of each probe.
- `mathematics/topoi/higher.anders` — object classifiers and descent for an (∞,1)-topos.
- `mathematics/topoi/covering.anders` — covering spaces and path lifting.
- `mathematics/topoi/brouwer.anders` — retractions and the shape of a type, as the setting of Brouwer's theorem.
- `mathematics/topoi/etale_topos.anders` — formally étale ring homomorphisms and the étale topos of a scheme.
- `mathematics/topoi/pythagor.anders` — the classifying toposes of the Pythagorean interpretations.

## mathematics/homotopy

Homotopy theory studies spaces through paths, spheres, cells, and spectra, together with colimits,
truncations, and the equivariant, rational, chromatic, directed, and A¹ variants.

- `mathematics/homotopy/a1.anders` — the affine line, elementary homotopies, and A¹-invariance.
- `mathematics/homotopy/homotopy.anders` — homotopy groups.
- `mathematics/homotopy/loop.anders` — loop spaces of pointed types.
- `mathematics/homotopy/suspension.anders` — suspension.
- `mathematics/homotopy/join.anders` — the join.
- `mathematics/homotopy/pushout.anders` — homotopy pushouts.
- `mathematics/homotopy/pullback.anders` — homotopy pullbacks and homotopy fibers.
- `mathematics/homotopy/coequalizer.anders` — coequalizers.
- `mathematics/homotopy/colim.anders` — colimits.
- `mathematics/homotopy/quotient.anders` — quotients.
- `mathematics/homotopy/quotient2.anders` — 2-quotients and bigons.
- `mathematics/homotopy/setquot.anders` — set quotients.
- `mathematics/homotopy/truncation.anders` — truncation.
- `mathematics/homotopy/constcubes.anders` — squares and the constant cubes of a path.
- `mathematics/homotopy/S1.anders` — the circle.
- `mathematics/homotopy/S2.anders` — the 2-sphere.
- `mathematics/homotopy/S3.anders` — the 3-sphere.
- `mathematics/homotopy/Sn.anders` — the n-sphere.
- `mathematics/homotopy/Snw.anders` — the n-sphere as a W-type.
- `mathematics/homotopy/RPn.anders` — real projective space.
- `mathematics/homotopy/hopf.anders` — the Hopf fibration.
- `mathematics/homotopy/hs.anders` — the hub-and-spoke disk.
- `mathematics/homotopy/hsw.anders` — the hub-and-spoke higher inductive type through W-types and coequalizers.
- `mathematics/homotopy/KG1.anders` — the Eilenberg–MacLane space K(G, 1).
- `mathematics/homotopy/KGn.anders` — Eilenberg–MacLane spaces K(G, n).
- `mathematics/homotopy/wedge.anders` — the wedge sum.
- `mathematics/homotopy/smash.anders` — the smash product.
- `mathematics/homotopy/cw.anders` — CW complexes by cell attachment.
- `mathematics/homotopy/simplicial.anders` — simplicial sets, horns, and Kan complexes.
- `mathematics/homotopy/james.anders` — the James construction.
- `mathematics/homotopy/higher_groups.anders` — higher groups and the long exact sequence as data.
- `mathematics/homotopy/connectivity.anders` — connectivity, with Blakers–Massey, Freudenthal, and Seifert–van Kampen as data.
- `mathematics/homotopy/localization.anders` — localization and fracture squares as data.
- `mathematics/homotopy/bsu.anders` — the classifying spaces BSU and BSO. U(1) is the circle, with phase, multiplication, and integer winding. SU(2) is the 3-sphere. The fiber of BSU(n) → BSU(n+1) is a sphere, and at n = 2 that sphere is S⁵.
- `mathematics/homotopy/tspectra.anders` — T-spectra in the sense of Jardine.
- `mathematics/homotopy/local.anders` — Jardine's local homotopy theory.
- `mathematics/homotopy/imaginaroid.anders` — the Cayley–Dickson construction through imaginaroids.
- `mathematics/homotopy/equivariant.anders` — a monoid acting on a space, with unit and associativity paths.
- `mathematics/homotopy/rational.anders` — a Sullivan algebra: generators, a product, and a differential.
- `mathematics/homotopy/chromatic.anders` — a chromatic tower of spectra.
- `mathematics/homotopy/padic.anders` — a space with a tower of approximations.
- `mathematics/homotopy/directed.anders` — a directed space, with reflexive and composable dipaths.
- `mathematics/homotopy/proper.anders` — a proper map, sending compact subspaces to compact subspaces.
- `mathematics/homotopy/parameterized.anders` — an ex-space: a base, a fiber, and a section.
- `mathematics/homotopy/persistent.anders` — a persistence module, levels indexed by the natural numbers.
- `mathematics/homotopy/discrete.anders` — a directed graph with an opposite edge.
- `mathematics/homotopy/localic.anders` — a locale: opens, inclusion, and a meet.
- `mathematics/homotopy/spin.anders` — successive lifts of a frame through spin, string, and fivebrane.

## mathematics/cohomology

Cohomology assigns algebraic invariants to spaces, algebras, and stacks,
from cochain complexes and Eilenberg–MacLane cohomology through the six
functors to K-theory and differential characters.

- `mathematics/cohomology/cochain.anders` — cochain complexes and differential graded algebras.
- `mathematics/cohomology/dgca.anders` — a differential graded-commutative algebra: a differential graded algebra with the signed commutativity law.
- `mathematics/cohomology/grassmann.anders` — a Grassmann algebra: a differential graded-commutative algebra with zero differential.
- `mathematics/cohomology/hom_tensor.anders` — Hom, tensor product, and the tensor-hom adjunction.
- `mathematics/cohomology/z_cohom.anders` — cohomology with integer coefficients.
- `mathematics/cohomology/eilenberg.anders` — Eilenberg–MacLane cohomology, the Eilenberg–Steenrod interface.
- `mathematics/cohomology/chevalley.anders` —  Chevalley–Eilenberg cohomology.
- `mathematics/cohomology/mayer_vietoris.anders` — the Mayer–Vietoris sequence of a pushout.
- `mathematics/cohomology/cellular_cohom.anders` — cellular cohomology and a cohomology ring.
- `mathematics/cohomology/stable.anders` — spectra and the nine spectral sequences.
- `mathematics/cohomology/operations.anders` — cohomology operations, Steenrod squares, and the Bockstein.
- `mathematics/cohomology/setfamily.anders` — the six functors on families of sets.
- `mathematics/cohomology/yoga.anders` — the six-functor formalism.
- `mathematics/cohomology/derived.anders` — projective and injective modules, resolutions, and derived functors.
- `mathematics/cohomology/etale_cohom.anders` — the étale site and étale sheaves.
- `mathematics/cohomology/crystalline.anders` — infinitesimal thickenings and crystalline cohomology.
- `mathematics/cohomology/derham_cohom.anders` — the de Rham complex in the infinitesimal modality.
- `mathematics/cohomology/modal.anders` — modules modal for the infinitesimal, flat, and sharp modalities, and a precategory with a modal endofunctor.
- `mathematics/cohomology/brst.anders` — BRST cohomology of a ℤ/2-graded algebra and the BV formalism.
- `mathematics/cohomology/supergeo.anders` — supergeometry and the BRST cohomology of super-objects.
- `mathematics/cohomology/ktheory.anders` — the Grothendieck group of a commutative monoid, and the degree-zero coefficients of the complex and real K-theory rows.
- `mathematics/cohomology/elliptic.anders` — an elliptic curve with an endomorphism of its spectrum.
- `mathematics/cohomology/cobordism.anders` — a cobordism class of a manifold with boundary.
- `mathematics/cohomology/motivic.anders` — a bidegree cohomology theory on functors of points: contravariant pullback, A¹-invariance, and the constant theory.
- `mathematics/cohomology/hochschild.anders` — an algebra and its Hochschild cochains.
- `mathematics/cohomology/differential.anders` — a differential character and its curvature.
- `mathematics/cohomology/dolbeault.anders` — bigraded forms with ∂ and ∂̄.
- `mathematics/cohomology/equivariant.anders` — cochains with an equivariance map for a group action.
- `mathematics/cohomology/hyper.anders` — a hypercochain: an open cover, a complex, and a differential.
- `mathematics/cohomology/relative.anders` — cochains of a pair of a space and a subspace.
- `mathematics/cohomology/twisted_cohom.anders` — a local system.
- `mathematics/cohomology/anomaly.anders` — a phase of a field and an endomap of that phase.

## mathematics/geometry

Geometry is the theory of spaces with smooth, algebraic, metric, causal, or field structure,
from formal manifolds and Cartan geometry through synthetic differential geometry to gravity,
gauge theory, and the standard model.

- `mathematics/geometry/manifold.anders` — formal manifolds and G-structures.
- `mathematics/geometry/bundle.anders` — families and fibrations.
- `mathematics/geometry/cartan.anders` — Cartan connections, differential forms, and Klein geometry.
- `mathematics/geometry/disc.anders` — the infinitesimal disk, the neighbour relation, and the infinitesimal shape.
- `mathematics/geometry/sdg.anders` — synthetic differential geometry after Kock, with the Kock–Lawvere axiom as data of a ring.
- `mathematics/geometry/cinf.anders` — a C∞-ring as a Kock–Lawvere ring, and the adjunction between jets and maps out of D.
- `mathematics/geometry/derham.anders` — the de Rham complex and integration.
- `mathematics/geometry/etale.anders` — étale maps.
- `mathematics/geometry/scheme.anders` — schemes as functors of points.
- `mathematics/geometry/nisnevich.anders` — Noetherian rings and schemes, elementary Nisnevich squares, and the sheaf condition on those squares.
- `mathematics/geometry/diffeology.anders` — a diffeological space: points and plots.
- `mathematics/geometry/smoothmanifold.anders` — a smooth chart, an étale span into a model and into the carrier, and a jointly surjective atlas.
- `mathematics/geometry/smoothgrpd.anders` — a smooth groupoid whose smoothness is the formal disc, and a smooth 2-groupoid.
- `mathematics/geometry/synthdiff.anders` — a synthetic differential infinity-groupoid: a smooth 2-groupoid whose source and target differentiate along the formal disc.
- `mathematics/geometry/liegroup.anders` — a Lie group: a group whose carrier carries a smooth atlas, with translations and conjugation as equivalences.
- `mathematics/geometry/difftop.anders` — a Morse function.
- `mathematics/geometry/sag.anders` — synthetic algebraic geometry after Cherubini–Coquand–Hutzler: schemes are types, and sagFoundation packages locality, synthetic quasi-coherence, and Z-choice.
- `mathematics/geometry/symplectic.anders` — a skew pairing of formal discs, with almost complex, Hermitian, and Kähler structure.
- `mathematics/geometry/csinf.anders` — the infinity Chern–Simons table: a symplectic pairing, a Poisson Lie algebroid, and a Courant Lie 2-algebroid.
- `mathematics/geometry/riemannian.anders` — a V-manifold with a symmetric pairing of formal discs, and the space forms of curvature 0, 1, and −1.
- `mathematics/geometry/complex.anders` — a complex manifold: an étale atlas whose legs intertwine almost complex structures, with holomorphic transitions.
- `mathematics/geometry/conformal.anders` — a conformal class of formal-disc metrics: unit rescaling, the equivalence, and conformal maps.
- `mathematics/geometry/jet.anders` — the formal jet comonad of a family, with counit, comultiplication, and prolongation.
- `mathematics/geometry/lagrangian.anders` — a Lagrangian on configurations and velocities, the chain rule, the critical locus of a supplied action, and a Hamiltonian system on a skew pairing.
- `mathematics/geometry/fieldtheory.anders` — a field bundle and a local Lagrangian on its formal jet, with the covariant phase space as the critical locus of a supplied action.
- `mathematics/geometry/lorentz.anders` — a Lorentzian G-structure, and the reduction of a frame G-structure along a map of classifying spaces.
- `mathematics/geometry/special_rel.anders` — special relativity: a Lorentz reduction together with the G-structure on the point, a time orientation, inertial maps of that framing, and an electromagnetic potential whose gauge does not change the field strength.
- `mathematics/geometry/general_rel.anders` — general relativity: the point G-structure with a Lorentz reduction, a time-oriented spacetime, and Einstein's equation as the critical locus of a supplied action.
- `mathematics/geometry/blackhole.anders` — a black hole as a region of a generally relativistic spacetime, with that spacetime's point G-structure and Lorentz G-structure.
- `mathematics/geometry/kaluzaklein.anders` — Kaluza–Klein theory as gravity on a total space with a fiber connection.
- `mathematics/geometry/bfgravity.anders` — gravity as a BF theory.
- `mathematics/geometry/krein.anders` — Krein spaces.
- `mathematics/geometry/noncommutative.anders` — a spectral triple.
- `mathematics/geometry/higher.anders` — a dg-manifold: a carrier, a graded-commutative algebra of functions whose differential squares to zero, a pointwise evaluation, and maps preserving cup product and evaluation.
- `mathematics/geometry/orbifold.anders` — an orbifold chart with a local group action.
- `mathematics/geometry/optics.anders` — a ray, a wave, and propagation.
- `mathematics/geometry/gauge.anders` — the gauge dictionary: a connection, a 1-form potential, its curvature, gauge equivalence, and minimal coupling as parallel transport.
- `mathematics/geometry/yangmills.anders` — Yang–Mills theory: a gauge field, abelian curvature invariant under an exact shift, the critical locus of a supplied action, and an SU(n) theory packaged with a BSU tower.
- `mathematics/geometry/instanton.anders` — an instanton as a bundle with a Yang–Mills field, including the flat trivial connection.
- `mathematics/geometry/highergauge.anders` — higher gauge theory of Maxwell type, a closed 1-form, and of Chern–Simons type, a flat connection whose extended Lagrangian is the infinity Chern–Simons table.
- `mathematics/geometry/supergravity.anders` — supergravity on the nLab list: eleven dimensions down to two, the ten-dimensional split, the twelve-dimensional non-Lorentzian class, the spinning particle and the spinning string, a super-Cartan field on the point G-structure with a gravitino, and the heterotic and type II sigma-models on that field.
- `mathematics/geometry/quantization.anders` — a prequantum map from a classical carrier to a quantum carrier.
- `mathematics/geometry/tqft.anders` — topological field theory in the nLab list: a global assignment of bordisms to states, an extended theory with corners, the cobordism hypothesis as a map from dualizable objects, and the examples in dimensions 2, 3, and 4.
- `mathematics/geometry/string.anders` — string theory on the nLab list: the worldsheet sigma-model, the critical models from the bosonic string through the five superstrings, M-theory, and the topological A- and B-models, with the shared brane table.
- `mathematics/geometry/standard.anders` — the Standard Model: the U(1) photon, the SU(2) weak boson, the strong force as a transitive action on S⁵ with fiber SU(2), a naive product gauge group and an exact group with a sixth-power element, three fermion generations, a classical Higgs field, and the Kaluza–Klein, spectral, and string variations.
- `mathematics/geometry/gut.anders` — the nLab list of grand unified theories: SU(5), the D-series, the E-series with the question mark on E₇ and E₈, flipped SU(5), and the Pati–Salam product.

## spheres/chromatic

Хроматична теорія.

* `spheres/chromatic/cyclotomic.anders`
* `spheres/chromatic/descent.anders`
* `spheres/chromatic/equi.anders`
* `spheres/chromatic/height.anders`
* `spheres/chromatic/nilpotence.anders`
* `spheres/chromatic/redshift.anders` — Хроматичний принцип червоного зсуву Ausoni і Rognes.
* `spheres/chromatic/Tn.anders`

## spheres/comb

Wu / Bartholdi лінія.

* `spheres/comb/bartholdi.anders`
* `spheres/comb/braids.anders`
* `spheres/comb/derived_functors.anders`
* `spheres/comb/dimension.anders`
* `spheres/comb/nontrivial.anders`
* `spheres/comb/patterns.anders`
* `spheres/comb/wu.anders`

## spheres/comp

* `spheres/comp/exotic_spheres.anders`
* `spheres/comp/machine.anders`
* `spheres/comp/mervaire.anders`
* `spheres/comp/stable_stems.anders`
* `spheres/comp/toda.anders`
* `spheres/comp/unstable.anders`

## spheres/eq

Еквіваріантна спектральна теорія.

* `spheres/eq/genuine.anders`
* `spheres/eq/geometric.anders`
* `spheres/eq/keq.anders`
* `spheres/eq/mackey.anders`
* `spheres/eq/rog.anders`
* `spheres/eq/tambara.anders`

## spheres/higher

∞-категорії, вища алгебра.

* `spheres/higher/cobordism.anders`
* `spheres/higher/derived.anders`
* `spheres/higher/factorization.anders`
* `spheres/higher/infty.anders`
* `spheres/higher/lurie.anders`
* `spheres/higher/operads.anders`
* `spheres/higher/spectra.anders`

## spheres/k

Топологічна К-Теорія.

* `spheres/k/filtered.anders`
* `spheres/k/hermitian.anders`
* `spheres/k/motivic_k.anders`
* `spheres/k/negative.anders`
* `spheres/k/spectra.anders`
* `spheres/k/stacks.anders`
* `spheres/k/waldhausen.anders`

## spheres/motivic

Мотивні гомотопії.

* `spheres/motivic/A1.anders`
* `spheres/motivic/adams.anders`
* `spheres/motivic/ctau.anders`
* `spheres/motivic/fields.anders`
* `spheres/motivic/mmf.anders`
* `spheres/motivic/slices.anders`
* `spheres/motivic/stems.anders`

## spheres/trace

Сліди.

* `spheres/trace/equivariant.anders`
* `spheres/trace/KH.anders`
* `spheres/trace/TC.anders`
* `spheres/trace/THH.anders`
* `spheres/trace/ku.anders`
* `spheres/trace/perfectoid.anders`
* `spheres/trace/redshift_K.anders`
* `spheres/trace/syntomic.anders`

## stacks/commutative

Commutative algebra is the theory of rings and their ideals, from localization,
dimension, and differentials through Galois theory to almost rings, Witt vectors, and p-divisible groups.

- `stacks/commutative/localization.anders` — multiplicative sets, localization, the maximal-ideal form of a local ring, and flat modules.
- `stacks/commutative/local_ring.anders` — units in a commutative ring, the sum criterion for a local ring, and a local homomorphism.
- `stacks/commutative/square_zero.anders` — a square-zero ideal and the unique-lifting property of a formally étale ring map.
- `stacks/commutative/spectrum.anders` — the prime spectrum and the Zariski topology.
- `stacks/commutative/noetherian.anders` — Noetherian and Artinian rings, and Krull dimension.
- `stacks/commutative/flatness.anders` — faithfully flat algebras.
- `stacks/commutative/henselian.anders` — Henselian and strictly Henselian local rings.
- `stacks/commutative/valuation.anders` — valuation rings, discrete valuation rings, and completion.
- `stacks/commutative/regular.anders` — regular sequences, depth, and Cohen–Macaulay rings.
- `stacks/commutative/differentials.anders` — derivations and Kähler differentials.
- `stacks/commutative/dualizing.anders` — dualizing modules.
- `stacks/commutative/galois.anders` — Galois extensions and the Brauer group.
- `stacks/commutative/divided_powers.anders` — divided-power ideals.
- `stacks/commutative/rig.anders` — Tate algebras and affinoid algebras.
- `stacks/commutative/almost.anders` — an almost ring, a ring with an ideal of almost-zero elements.
- `stacks/commutative/f1.anders` — a scheme over the field with one element, as a combinatorial carrier.
- `stacks/commutative/witt.anders` — Witt vectors, with ghost components and Verschiebung.
- `stacks/commutative/pdivisible.anders` — a p-divisible group, as a tower of levels.

## stacks/sites

A site is a category with coverings. The modules run from a pretopology through the Zariski,
étale, smooth, fppf, and fpqc topologies to sheaves, modules, and stacks in groupoids.
The Nisnevich site lives with geometry.

- `stacks/sites/grothendieck.anders` — Grothendieck pretopologies.
- `stacks/sites/zariski.anders` — the Zariski site.
- `stacks/sites/etale.anders` — the étale site.
- `stacks/sites/smooth.anders` — the smooth site.
- `stacks/sites/fppf.anders` — the fppf site.
- `stacks/sites/fpqc.anders` — fpqc covers and faithfully flat descent.
- `stacks/sites/effective.anders` — effective faithfully flat descent for modules.
- `stacks/sites/sheafification.anders` — sheafification and points of a site.
- `stacks/sites/hypercover.anders` — Čech nerves and hypercovers.
- `stacks/sites/gluing.anders` — Artin gluing of toposes.
- `stacks/sites/modules.anders` — ringed sites and sheaves of modules.
- `stacks/sites/topoi.anders` — geometric morphisms and locally ringed sites.
- `stacks/sites/stacks_fib.anders` — categories fibered in groupoids, stacks, and gerbes.

## stacks/schemes

Scheme theory is the geometry of rings: affine and projective schemes, morphisms, divisors,
blow-ups, formal schemes, group schemes, and ind-schemes.

- `stacks/schemes/affine.anders` — affine schemes and the Spec/Γ adjunction.
- `stacks/schemes/schemes.anders` — glueing of schemes and the valuative criteria.
- `stacks/schemes/morphisms.anders` — closed immersions, separated morphisms, and finite morphisms.
- `stacks/schemes/proj.anders` — graded rings and projective space.
- `stacks/schemes/divisors.anders` — invertible sheaves and Cartier divisors.
- `stacks/schemes/blowup.anders` — blow-ups and the exceptional divisor.
- `stacks/schemes/group_schemes.anders` — group schemes and the additive and multiplicative groups.
- `stacks/schemes/limits.anders` — filtered limits of rings and schemes.
- `stacks/schemes/formal.anders` — formal schemes and the theorem on formal functions as data.
- `stacks/schemes/indscheme.anders` — an ind-scheme, as a tower of schemes.

## stacks/spaces

Algebraic spaces and algebraic stacks are the quotients of schemes by étale and smooth groupoids,
together with their morphisms, sheaves, and moduli.

- `stacks/spaces/groupoids.anders` — groupoid schemes and equivalence relations.
- `stacks/spaces/alg_spaces.anders` — algebraic spaces as étale equivalence relations.
- `stacks/spaces/space_morph.anders` — morphisms of algebraic spaces.
- `stacks/spaces/alg_stacks.anders` — algebraic stacks and a Deligne–Mumford atlas as data.
- `stacks/spaces/dm.anders` — a Deligne–Mumford atlas.
- `stacks/spaces/artin.anders` — Artin's representability axioms.
- `stacks/spaces/stack_sheaves.anders` — quasi-coherent modules on an algebraic stack.
- `stacks/spaces/quot.anders` — Quot, Hilbert, and Grassmann functors.
- `stacks/spaces/moduli.anders` — quotient stacks and coarse moduli spaces.

## stacks/varieties

A variety is an integral scheme of finite type over a field.
The modules add curves, surfaces, cycles, abelian varieties, and arithmetic.

- `stacks/varieties/varieties.anders` — varieties over a field and their function fields.
- `stacks/varieties/curves.anders` — algebraic curves, genus, and stable curves.
- `stacks/varieties/surfaces.anders` — algebraic surfaces and the intersection form.
- `stacks/varieties/resolution.anders` — resolution of surface singularities.
- `stacks/varieties/chow.anders` — algebraic cycles and Chow groups.
- `stacks/varieties/semistable.anders` — semistable reduction.
- `stacks/varieties/abelian_var.anders` — an abelian variety as a commutative group of points.
- `stacks/varieties/arithmetic.anders` — adèles, cyclotomic extensions, and Drinfeld modules.

## stacks/cohomology

Cohomology of schemes records sheaf, coherent, étale, crystalline, pro-étale,
de Rham, Hodge, syntomic, ℓ-adic, rigid, and Weil invariants.

- `stacks/cohomology/sheaf_cohom.anders` — abelian sheaves and the Čech complex.
- `stacks/cohomology/coherent_cohom.anders` — coherent cohomology and Serre vanishing as data.
- `stacks/cohomology/etale.anders` — étale morphisms and the small étale site of a scheme.
- `stacks/cohomology/fundamental.anders` — the étale fundamental group.
- `stacks/cohomology/crystalline.anders` — divided powers and the crystalline site.
- `stacks/cohomology/pro_etale.anders` — the pro-étale topology and continuous cohomology.
- `stacks/cohomology/derham.anders` — the algebraic de Rham complex and the Hodge filtration.
- `stacks/cohomology/proper_bc.anders` — proper base change and compactly supported pushforward as data.
- `stacks/cohomology/weil.anders` — the axioms of a Weil cohomology.
- `stacks/cohomology/syntomic.anders` — syntomic coefficients.
- `stacks/cohomology/ladic.anders` — ℓ-adic coefficients.
- `stacks/cohomology/rigid.anders` — rigid coefficients and restriction.
- `stacks/cohomology/hodge.anders` — a Hodge filtration and complex conjugation.

## stacks/derived

Derived geometry replaces rings by complexes and spectra: shifts, cones, the derived category,
perfect complexes, the cotangent complex, derived varieties, spectral rings, and mirror pairs.

- `stacks/derived/abelian.anders` — short exact sequences and the snake lemma as data.
- `stacks/derived/complexes.anders` — homotopies of cochain maps and mapping cones.
- `stacks/derived/triangulated.anders` — triangulated categories and exact functors.
- `stacks/derived/derived_cat.anders` — the derived category as roofs of quasi-isomorphisms.
- `stacks/derived/perfect.anders` — perfect complexes and K-injective complexes.
- `stacks/derived/duality.anders` — dualizing complexes and Grothendieck–Serre duality as data.
- `stacks/derived/cotangent.anders` — the naive cotangent complex.
- `stacks/derived/derived_var.anders` — simplicial commutative rings and derived intersections.
- `stacks/derived/derived_qcoh.anders` — the derived category of quasi-coherent sheaves.
- `stacks/derived/spectral.anders` — a spectral ring.
- `stacks/derived/mirror.anders` — a mirror pair, comparing a Fukaya carrier with a derived carrier.
- `stacks/derived/dg_scheme.anders` — a dg-scheme: a scheme with a differential graded-commutative algebra of functions surjecting onto the degree-zero cocycles.

## stacks/deformations

Deformation theory studies how a geometric object moves in a family: square-zero thickenings,
predeformations, Schlessinger's conditions, obstructions, Artin approximation, and derived thickenings.

- `stacks/deformations/thickenings.anders` — square-zero extensions.
- `stacks/deformations/predeformation.anders` — Artinian local algebras and predeformation functors.
- `stacks/deformations/schlessinger.anders` — Schlessinger's conditions and versal hulls as data.
- `stacks/deformations/obstructions.anders` — obstruction theories for lifts of modules.
- `stacks/deformations/artin_def.anders` — formal objects and Artin algebraization as data.
- `stacks/deformations/derived_def.anders` — a classical point, its derived thickenings, and an obstruction map.

## Author

* Maksym Sokhatskyi
