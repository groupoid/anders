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

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{book.anders} & \textrm{imports every library module once into one context} \\
  \end{array}
$$

## foundations/logic

Logic is the theory of propositions, proofs, and the languages that state them:
Hilbert systems, constructive sets, the internal language, and the encodings of classical principles.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{aristotle.anders} & \textrm{Aristotelian syllogistic, square of opposition, and moods} \\
    \texttt{awodey.anders} & \textrm{an impredicative encoding of inductive types} \\
    \texttt{ch.anders} & \textrm{a port of the Flypitch encoding of the continuum...} \\
    \texttt{classical.anders} & \textrm{excluded middle as a type, and a choice function on a...} \\
    \texttt{constructive.anders} & \textrm{a Bishop set} \\
    \texttt{favonia.anders} & \textrm{transport, coercion, and congruence, and a nonduality...} \\
    \texttt{hlyvenko.anders} & \textrm{the double-negation translation between intuitionistic...} \\
    \texttt{internal.anders} & \textrm{the Mitchell-Benabou language of an elementary topos} \\
    \texttt{kraus.anders} & \textrm{categories with families as an internal model of type...} \\
    \texttt{mipham.anders} & \textrm{ten unit types naming the stages of Mipham's formal...} \\
    \texttt{rf.anders} & \textrm{Godel-Kleene primitive and mu-recursive functions} \\
    \texttt{sentence.anders} & \textrm{two sentence codes, a sentence and its negation, with...} \\
    \texttt{set\_theory.anders} & \textrm{Aczel's iterative hierarchy as constructive set theory} \\
    \texttt{systems.anders} & \textrm{Hilbert-style deductive systems for propositional logic} \\
  \end{array}
$$

## foundations/mltt

Martin-Löf type theory is the theory of types and terms: empty and unit types, products, sums, numbers,
finite collections, and a syntax of the theory.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{bool.anders} & \textrm{booleans} \\
    \texttt{either.anders} & \textrm{coproducts} \\
    \texttt{fin.anders} & \textrm{finite sets} \\
    \texttt{inductive.anders} & \textrm{induction for the empty type and the unit type} \\
    \texttt{lambda.anders} & \textrm{a tagged syntax of variables, universes, products...} \\
    \texttt{linear.anders} & \textrm{linear implication} \\
    \texttt{list.anders} & \textrm{lists} \\
    \texttt{maybe.anders} & \textrm{the option type} \\
    \texttt{mltt.anders} & \textrm{a reality check of paths, identity, and the dependent...} \\
    \texttt{nat.anders} & \textrm{natural numbers} \\
    \texttt{natw.anders} & \textrm{homotopy natural numbers} \\
    \texttt{observational.anders} & \textrm{observational equality} \\
    \texttt{pi.anders} & \textrm{dependent products} \\
    \texttt{proto.anders} & \textrm{negation and composition of functions} \\
    \texttt{sigma.anders} & \textrm{dependent sums} \\
    \texttt{stream.anders} & \textrm{a stream, a function from the natural numbers, with...} \\
    \texttt{vec.anders} & \textrm{vectors} \\
  \end{array}
$$

## foundations/modal

A modality is an operator on types, with the flat, sharp, infinitesimal, shape, reduction, rheonomy,
and twisted operators, and the modal dependent product of simplicial type theory.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{flat.anders} & \textrm{the flat modality} \\
    \texttt{infinitesimal.anders} & \textrm{the infinitesimal modality Im, coreduction, and the de...} \\
    \texttt{modality.anders} & \textrm{a modality} \\
    \texttt{reduction.anders} & \textrm{reduction and the infinitesimal-flat modality, the two...} \\
    \texttt{rheonomy.anders} & \textrm{the fermionic, bosonic, and rheonomy operators} \\
    \texttt{shape.anders} & \textrm{the shape modality, with unit and multiplication} \\
    \texttt{sharp.anders} & \textrm{the sharp modality} \\
    \texttt{stt.anders} & \textrm{the modal dependent product of simplicial type theory} \\
    \texttt{twisted.anders} & \textrm{the twisted modality} \\
  \end{array}
$$

## foundations/univalent

Univalent foundations takes identity to be a path and cuts propositions, sets, and equivalences out of paths.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{cartesian.anders} & \textrm{coercion along the endpoints of the interval} \\
    \texttt{equiv.anders} & \textrm{equivalences} \\
    \texttt{extensionality.anders} & \textrm{function extensionality} \\
    \texttt{hedberg.anders} & \textrm{stability and discreteness, and the sets they determine} \\
    \texttt{iso.anders} & \textrm{isomorphisms} \\
    \texttt{path.anders} & \textrm{path types} \\
    \texttt{prop.anders} & \textrm{propositions} \\
  \end{array}
$$

## mathematics/algebra

Algebra is the theory of operations and equations, from monoids, groups, and rings through Hopf,
Lie, and universal algebra to representations, operads, and higher rings.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{affine.anders} & \textrm{the affine group M\_s = G\_m |><| G\_a\^s, Kummer...} \\
    \texttt{ainfty.anders} & \textrm{A-infinity spaces, Segal spines, and non-symmetric operads} \\
    \texttt{algebra.anders} & \textrm{the aggregator of the basic algebraic modules} \\
    \texttt{char0.anders} & \textrm{characteristic-zero fields, integer embeddings, and...} \\
    \texttt{deriv.anders} & \textrm{derivations over a field, universal Kahler...} \\
    \texttt{einfty.anders} & \textrm{a monoid whose higher homotopies are further data} \\
    \texttt{expfield.anders} & \textrm{exponential fields, exponential graphs, and the...} \\
    \texttt{field.anders} & \textrm{integral domains, division rings, and fields} \\
    \texttt{group.anders} & \textrm{monoids, groups, and abelian groups} \\
    \texttt{homology.anders} & \textrm{kernels, images, and the homology of group homomorphisms} \\
    \texttt{hopfalg.anders} & \textrm{Hopf algebras and convolution} \\
    \texttt{int.anders} & \textrm{integers} \\
    \texttt{jet.anders} & \textrm{binomial jet-space counting, the constructive least...} \\
    \texttt{lie.anders} & \textrm{Lie algebras and Leibniz algebras} \\
    \texttt{linear.anders} & \textrm{vector spaces and linear maps} \\
    \texttt{linfty.anders} & \textrm{N-graded L-inf-algebras: a differential, a binary...} \\
    \texttt{linind.anders} & \textrm{linear independence over a field, dual functional...} \\
    \texttt{operad.anders} & \textrm{non-symmetric operads of positive arity, with partial...} \\
    \texttt{order.anders} & \textrm{ordered commutative rings} \\
    \texttt{poly.anders} & \textrm{multivariate integer polynomials, algebraic...} \\
    \texttt{pythagor.anders} & \textrm{the irrationality of p and the categories underlying...} \\
    \texttt{rat.anders} & \textrm{formal rationals over a characteristic-zero field...} \\
    \texttt{representation.anders} & \textrm{a monoid acting on a carrier, with unit and...} \\
    \texttt{ring.anders} & \textrm{rings, ideals, and modules} \\
    \texttt{subgroup.anders} & \textrm{subgroups, normal subgroups, and factor groups} \\
    \texttt{super.anders} & \textrm{Z/2-graded modules and superalgebras} \\
    \texttt{susy.anders} & \textrm{supersymmetry of one supercharge: a unital operator...} \\
    \texttt{transcendence.anders} & \textrm{transcendence degree lower bounds via injective...} \\
    \texttt{ualgebra.anders} & \textrm{Birkhoff signatures and their algebras} \\
    \texttt{valuation.anders} & \textrm{discrete vanishing orders on formal power series and...} \\
  \end{array}
$$

## mathematics/analysis

Analysis is the theory of limits, measure, operators, and quantum systems,
from general topology and the real line through distributions and Hilbert
space to quantum mechanics and field theory.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{adelic.anders} & \textrm{adelic comparison for tensors and Hodge filtrations...} \\
    \texttt{aqft.anders} & \textrm{a net of local algebras} \\
    \texttt{bell.anders} & \textrm{a Bell experiment: settings, observables, and a scalar...} \\
    \texttt{borel.anders} & \textrm{Borel sets and sigma-algebras generated by a family} \\
    \texttt{cexp.anders} & \textrm{formal exponential power series, the Cauchy product...} \\
    \texttt{complex.anders} & \textrm{complex analysis} \\
    \texttt{distribution.anders} & \textrm{distributions in the sense of Schwartz} \\
    \texttt{fourier.anders} & \textrm{a Fourier pair} \\
    \texttt{fredholm.anders} & \textrm{normed spaces, the Bochner integral, and Fredholm...} \\
    \texttt{gleason.anders} & \textrm{a measure on the observables of a quantum system} \\
    \texttt{hilbert.anders} & \textrm{Hilbert space and inner product spaces} \\
    \texttt{integrable.anders} & \textrm{commuting flows} \\
    \texttt{kochenspecker.anders} & \textrm{a valuation of the observables of a quantum system} \\
    \texttt{l2.anders} & \textrm{L\^2 spaces} \\
    \texttt{laurent.anders} & \textrm{an ordered metric line and its Laurent analogues} \\
    \texttt{monodromy.anders} & \textrm{wire size calculus, flag-state size formulas with...} \\
    \texttt{nonstandard.anders} & \textrm{a hyperreal line} \\
    \texttt{operator.anders} & \textrm{C*-algebras over a scalar involution, with positivity...} \\
    \texttt{pathintegral.anders} & \textrm{an amplitude of histories} \\
    \texttt{probability.anders} & \textrm{a probability space} \\
    \texttt{qinfo.anders} & \textrm{a quantum channel between two quantum systems} \\
    \texttt{quantum.anders} & \textrm{a quantum system: an inner product space and...} \\
    \texttt{real.anders} & \textrm{the Escard-Simpson interval object, the real line as a...} \\
    \texttt{renormalization.anders} & \textrm{a renormalization flow} \\
    \texttt{riemann.anders} & \textrm{the Riemann hypothesis as the critical-line formula...} \\
    \texttt{schanuel.anders} & \textrm{Schanuel's conjecture corollaries, Kahler differential...} \\
    \texttt{sigmaalg.anders} & \textrm{a ring of sets, a delta-ring, a sigma-ring, and an...} \\
    \texttt{tensorarith.anders} & \textrm{arithmetic tensor geometry: shared-index cost...} \\
    \texttt{tensorspec.anders} & \textrm{Euclidean geometry in the asymptotic spectrum of...} \\
    \texttt{thermo.anders} & \textrm{an equilibrium state, with energy, entropy, and...} \\
    \texttt{topology.anders} & \textrm{propositions and sets in the next universe, as the...} \\
  \end{array}
$$

## mathematics/categories

Category theory is the theory of composition: precategories, functors, natural transformations,
limits, monads, monoidal structure, and the higher carriers of bicategories, quasi-categories,
model categories, and dg-categories.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{abelian.anders} & \textrm{zero objects and binary products and coproducts} \\
    \texttt{adjunction.anders} & \textrm{adjunctions} \\
    \texttt{arrow.anders} & \textrm{the arrow category, with the domain and codomain functors} \\
    \texttt{bicategory.anders} & \textrm{objects, 1-cells, 2-cells, and identity 2-cells} \\
    \texttt{cartesian.anders} & \textrm{cartesian closed categories: binary products and...} \\
    \texttt{cat.anders} & \textrm{the category of small precategories and functors} \\
    \texttt{category.anders} & \textrm{categories and precategories} \\
    \texttt{category1.anders} & \textrm{a large precategory: identities, composition, and...} \\
    \texttt{cobordism.anders} & \textrm{closed manifolds, bordisms, identities, and composition} \\
    \texttt{complicial.anders} & \textrm{a simplicial set with a marking} \\
    \texttt{comprehension.anders} & \textrm{comprehension categories} \\
    \texttt{descent.anders} & \textrm{monads, Chevalley bifibrations, and descent} \\
    \texttt{dgcat.anders} & \textrm{objects, graded homs, a differential, and composition} \\
    \texttt{enriched.anders} & \textrm{an enriched category, an enriched functor, and an...} \\
    \texttt{equivalence.anders} & \textrm{strong equivalence and opposite equivalence} \\
    \texttt{fibered.anders} & \textrm{fibred adjunctions, fibred sums, and fibred products} \\
    \texttt{fibration.anders} & \textrm{cartesian and cocartesian morphisms, cloven...} \\
    \texttt{functor.anders} & \textrm{functors and their composition} \\
    \texttt{groupoid.anders} & \textrm{groupoids, as categories in which every arrow is an...} \\
    \texttt{infinity\_monoidal.anders} & \textrm{objects, homs, a tensor, a unit, and a braiding 1-cell} \\
    \texttt{kan.anders} & \textrm{left and right Kan extensions} \\
    \texttt{limits.anders} & \textrm{initial and terminal objects, and pullbacks of cospan...} \\
    \texttt{modelcat.anders} & \textrm{objects, homs, weak equivalences, fibrations, and...} \\
    \texttt{monoidal.anders} & \textrm{a monoidal category, a braiding, and a monoid object} \\
    \texttt{natural.anders} & \textrm{natural transformations} \\
    \texttt{quasicategory.anders} & \textrm{simplices, faces, and degeneracies} \\
    \texttt{sip.anders} & \textrm{the structure identity principle} \\
    \texttt{slice.anders} & \textrm{the coslice a/F and the slice, recovered as the...} \\
    \texttt{spt.anders} & \textrm{structure-preserving theorems for group homomorphisms} \\
    \texttt{symmetric.anders} & \textrm{products, braidings, and symmetric monoidal data on a...} \\
    \texttt{universal.anders} & \textrm{initial and terminal arrows} \\
    \texttt{yoneda.anders} & \textrm{the Hom functor and the Yoneda map} \\
  \end{array}
$$

## mathematics/cohomology

Cohomology assigns algebraic invariants to spaces, algebras, and stacks,
from cochain complexes and Eilenberg–MacLane cohomology through the six
functors to K-theory and differential characters.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{anomaly.anders} & \textrm{a phase of a field and an endomap of that phase} \\
    \texttt{bott.anders} & \textrm{Complex 2-fold and real 8-fold Bott periodicity, K(p,q)} \\
    \texttt{brst.anders} & \textrm{BRST cohomology of a Z/2-graded algebra and the BV...} \\
    \texttt{cellular.anders} & \textrm{cellular cohomology and a cohomology ring} \\
    \texttt{chevalley.anders} & \textrm{Chevalley-Eilenberg cohomology} \\
    \texttt{clifford.anders} & \textrm{Clifford algebras C(p,q), Z/2-grading, ABS orientation} \\
    \texttt{cobordism.anders} & \textrm{a cobordism class of a manifold with boundary} \\
    \texttt{cochain.anders} & \textrm{cochain complexes and differential graded algebras} \\
    \texttt{crystalline.anders} & \textrm{infinitesimal thickenings and crystalline cohomology} \\
    \texttt{derham.anders} & \textrm{the de Rham complex in the infinitesimal modality} \\
    \texttt{derived.anders} & \textrm{projective and injective modules, resolutions, and...} \\
    \texttt{dgca.anders} & \textrm{a differential graded-commutative algebra: a...} \\
    \texttt{differential.anders} & \textrm{a differential character and its curvature} \\
    \texttt{dolbeault.anders} & \textrm{bigraded forms with d and d-bar} \\
    \texttt{eilenberg.anders} & \textrm{Eilenberg-MacLane cohomology, the Eilenberg-Steenrod...} \\
    \texttt{elliptic.anders} & \textrm{an elliptic curve with an endomorphism of its spectrum} \\
    \texttt{equivariant.anders} & \textrm{cochains with an equivariance map for a group action} \\
    \texttt{etale\_cohom.anders} & \textrm{the etale site and etale sheaves} \\
    \texttt{grassmann.anders} & \textrm{a Grassmann algebra: a differential graded-commutative...} \\
    \texttt{grothendieck.anders} & \textrm{Grothendieck group completion Gr(M) and universal property} \\
    \texttt{hochschild.anders} & \textrm{an algebra and its Hochschild cochains} \\
    \texttt{hom\_tensor.anders} & \textrm{Hom, tensor product, and the tensor-hom adjunction} \\
    \texttt{hyper.anders} & \textrm{a hypercochain: an open cover, a complex, and a...} \\
    \texttt{k0.anders} & \textrm{Locally trivial vector bundles, projective modules, and K0} \\
    \texttt{karoubi.anders} & \textrm{Idempotent splitting, Karoubi envelope, and Serre-Swan} \\
    \texttt{kato.anders} & \textrm{Heart of cohomology: derived functors and spectral seqs} \\
    \texttt{ktheory.anders} & \textrm{Re-export hub for Grothendieck, K0, and spectral modules} \\
    \texttt{mayer\_vietoris.anders} & \textrm{the Mayer-Vietoris sequence of a pushout} \\
    \texttt{modal.anders} & \textrm{modules modal for the infinitesimal, flat, and sharp...} \\
    \texttt{motivic.anders} & \textrm{a bidegree cohomology theory on functors of points...} \\
    \texttt{operations.anders} & \textrm{cohomology operations, Steenrod squares, and the Bockstein} \\
    \texttt{relative.anders} & \textrm{cochains of a pair of a space and a subspace} \\
    \texttt{relneg.anders} & \textrm{Relative K(phi), 5-term exact sequence, negative K(-n)} \\
    \texttt{riemannroch.anders} & \textrm{Thom isomorphism, Adams psi-k, Hurwitz-Radon, Chern char} \\
    \texttt{setfamily.anders} & \textrm{the six functors on families of sets} \\
    \texttt{spectral.anders} & \textrm{7-row algebraic spectral table and degree-zero KU0, KO0} \\
    \texttt{stable.anders} & \textrm{spectra and the nine spectral sequences} \\
    \texttt{supergeo.anders} & \textrm{supergeometry and the BRST cohomology of super-objects} \\
    \texttt{twisted\_cohom.anders} & \textrm{a local system} \\
    \texttt{yoga.anders} & \textrm{the six-functor formalism} \\
    \texttt{z\_cohom.anders} & \textrm{cohomology with integer coefficients} \\
  \end{array}
$$

## mathematics/geometry

Geometry is the theory of spaces with smooth, algebraic, metric, causal, or field structure,
from formal manifolds and Cartan geometry through synthetic differential geometry to gravity,
gauge theory, and the standard model.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{bfgravity.anders} & \textrm{gravity as a BF theory} \\
    \texttt{blackhole.anders} & \textrm{a black hole as a region of a generally relativistic...} \\
    \texttt{bundle.anders} & \textrm{families and fibrations} \\
    \texttt{cartan.anders} & \textrm{Cartan connections, differential forms, and Klein geometry} \\
    \texttt{cinf.anders} & \textrm{a C-inf-ring as a Kock-Lawvere ring, and the...} \\
    \texttt{complex.anders} & \textrm{a complex manifold: an etale atlas whose legs...} \\
    \texttt{conformal.anders} & \textrm{a conformal class of formal-disc metrics: unit...} \\
    \texttt{csinf.anders} & \textrm{the infinity Chern-Simons table: a symplectic pairing...} \\
    \texttt{derham.anders} & \textrm{the de Rham complex and integration} \\
    \texttt{diffeology.anders} & \textrm{a diffeological space: points and plots} \\
    \texttt{difftop.anders} & \textrm{a Morse function} \\
    \texttt{disc.anders} & \textrm{the infinitesimal disk, the neighbour relation, and...} \\
    \texttt{etale.anders} & \textrm{etale maps} \\
    \texttt{fieldtheory.anders} & \textrm{a field bundle and a local Lagrangian on its formal...} \\
    \texttt{gauge.anders} & \textrm{the gauge dictionary: a connection, a 1-form...} \\
    \texttt{general.anders} & \textrm{general relativity: the point G-structure with a...} \\
    \texttt{gut.anders} & \textrm{the nLab list of grand unified theories: SU(5), the...} \\
    \texttt{higher.anders} & \textrm{a dg-manifold: a carrier, a graded-commutative algebra...} \\
    \texttt{highergauge.anders} & \textrm{higher gauge theory of Maxwell type, a closed 1-form...} \\
    \texttt{instanton.anders} & \textrm{an instanton as a bundle with a Yang-Mills field...} \\
    \texttt{jet.anders} & \textrm{the formal jet comonad of a family, with counit...} \\
    \texttt{kaluzaklein.anders} & \textrm{Kaluza-Klein theory as gravity on a total space with a...} \\
    \texttt{krein.anders} & \textrm{Krein spaces} \\
    \texttt{lagrangian.anders} & \textrm{a Lagrangian on configurations and velocities, the...} \\
    \texttt{liegroup.anders} & \textrm{a Lie group: a group whose carrier carries a smooth...} \\
    \texttt{lorentz.anders} & \textrm{a Lorentzian G-structure, and the reduction of a frame...} \\
    \texttt{manifold.anders} & \textrm{formal manifolds and G-structures} \\
    \texttt{nisnevich.anders} & \textrm{Noetherian rings and schemes, elementary Nisnevich...} \\
    \texttt{noncommutative.anders} & \textrm{a spectral triple} \\
    \texttt{optics.anders} & \textrm{a ray, a wave, and propagation} \\
    \texttt{orbifold.anders} & \textrm{an orbifold chart with a local group action} \\
    \texttt{quantization.anders} & \textrm{a prequantum map from a classical carrier to a quantum...} \\
    \texttt{riemannian.anders} & \textrm{a V-manifold with a symmetric pairing of formal discs...} \\
    \texttt{sag.anders} & \textrm{synthetic algebraic geometry after...} \\
    \texttt{scheme.anders} & \textrm{schemes as functors of points} \\
    \texttt{sdg.anders} & \textrm{synthetic differential geometry after Kock, with the...} \\
    \texttt{smoothgrpd.anders} & \textrm{a smooth groupoid whose smoothness is the formal disc...} \\
    \texttt{smoothmanifold.anders} & \textrm{a smooth chart, an etale span into a model and into...} \\
    \texttt{special.anders} & \textrm{special relativity: a Lorentz reduction together with...} \\
    \texttt{standard.anders} & \textrm{the Standard Model: the U(1) photon, the SU(2) weak...} \\
    \texttt{string.anders} & \textrm{string theory on the nLab list: the worldsheet...} \\
    \texttt{supergravity.anders} & \textrm{supergravity on the nLab list: eleven dimensions down...} \\
    \texttt{symplectic.anders} & \textrm{a skew pairing of formal discs, with almost complex...} \\
    \texttt{synthdiff.anders} & \textrm{a synthetic differential infinity-groupoid: a smooth...} \\
    \texttt{tensor.anders} & \textrm{Schematic tensor networks over Vect(S) for base scheme S} \\
    \texttt{tqft.anders} & \textrm{topological field theory in the nLab list: a global...} \\
    \texttt{variety.anders} & \textrm{Affine algebraic varieties and algebraically closed fields} \\
    \texttt{yangmills.anders} & \textrm{Yang-Mills theory: a gauge field, abelian curvature...} \\
    \texttt{yves.anders} & \textrm{Lafont interaction combinators and HVM2/Bend SMC model} \\
  \end{array}
$$

## mathematics/homotopy

Homotopy theory studies spaces through paths, spheres, cells, and spectra, together with colimits,
truncations, and the equivariant, rational, chromatic, directed, and A¹ variants.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{KG1.anders} & \textrm{the Eilenberg-MacLane space K(G, 1)} \\
    \texttt{KGn.anders} & \textrm{Eilenberg-MacLane spaces K(G, n)} \\
    \texttt{RPn.anders} & \textrm{real projective space} \\
    \texttt{S1.anders} & \textrm{the circle} \\
    \texttt{S2.anders} & \textrm{the 2-sphere} \\
    \texttt{S3.anders} & \textrm{the 3-sphere} \\
    \texttt{Sn.anders} & \textrm{the n-sphere} \\
    \texttt{Snw.anders} & \textrm{the n-sphere as a W-type} \\
    \texttt{a1.anders} & \textrm{the affine line, elementary homotopies, and A\^1-invariance} \\
    \texttt{bsu.anders} & \textrm{the classifying spaces BSU and BSO. U(1) is the...} \\
    \texttt{chromatic.anders} & \textrm{a chromatic tower of spectra} \\
    \texttt{coequalizer.anders} & \textrm{coequalizers} \\
    \texttt{colim.anders} & \textrm{colimits} \\
    \texttt{connectivity.anders} & \textrm{connectivity, with Blakers-Massey, Freudenthal, and...} \\
    \texttt{constcubes.anders} & \textrm{squares and the constant cubes of a path} \\
    \texttt{cw.anders} & \textrm{CW complexes by cell attachment} \\
    \texttt{directed.anders} & \textrm{a directed space, with reflexive and composable dipaths} \\
    \texttt{discrete.anders} & \textrm{a directed graph with an opposite edge} \\
    \texttt{equivariant.anders} & \textrm{a monoid acting on a space, with unit and...} \\
    \texttt{fibsz.anders} & \textrm{Unstable and stable spherical fibrations as A-inf bundles} \\
    \texttt{higher\_groups.anders} & \textrm{higher groups and the long exact sequence as data} \\
    \texttt{homotopy.anders} & \textrm{homotopy groups} \\
    \texttt{hopf.anders} & \textrm{the Hopf fibration} \\
    \texttt{hs.anders} & \textrm{the hub-and-spoke disk} \\
    \texttt{hsw.anders} & \textrm{the hub-and-spoke higher inductive type through...} \\
    \texttt{imaginaroid.anders} & \textrm{the Cayley-Dickson construction through imaginaroids} \\
    \texttt{james.anders} & \textrm{the James construction} \\
    \texttt{join.anders} & \textrm{the join} \\
    \texttt{local.anders} & \textrm{Jardine's local homotopy theory} \\
    \texttt{localic.anders} & \textrm{a locale: opens, inclusion, and a meet} \\
    \texttt{localization.anders} & \textrm{localization and fracture squares as data} \\
    \texttt{loop.anders} & \textrm{loop spaces of pointed types} \\
    \texttt{padic.anders} & \textrm{a space with a tower of approximations} \\
    \texttt{parameterized.anders} & \textrm{an ex-space: a base, a fiber, and a section} \\
    \texttt{persistent.anders} & \textrm{a persistence module, levels indexed by the natural...} \\
    \texttt{proper.anders} & \textrm{a proper map, sending compact subspaces to compact...} \\
    \texttt{pullback.anders} & \textrm{homotopy pullbacks and homotopy fibers} \\
    \texttt{pushout.anders} & \textrm{homotopy pushouts} \\
    \texttt{quotient.anders} & \textrm{quotients} \\
    \texttt{quotient2.anders} & \textrm{2-quotients and bigons} \\
    \texttt{rational.anders} & \textrm{a Sullivan algebra: generators, a product, and a...} \\
    \texttt{setquot.anders} & \textrm{set quotients} \\
    \texttt{simplicial.anders} & \textrm{simplicial sets, horns, and Kan complexes} \\
    \texttt{smash.anders} & \textrm{the smash product} \\
    \texttt{specsz.anders} & \textrm{Z-indexed sphere spectra and negative-indexed spheres} \\
    \texttt{spin.anders} & \textrm{successive lifts of a frame through spin, string, and...} \\
    \texttt{suspension.anders} & \textrm{suspension} \\
    \texttt{truncation.anders} & \textrm{truncation} \\
    \texttt{tspectra.anders} & \textrm{T-spectra in the sense of Jardine} \\
    \texttt{wedge.anders} & \textrm{the wedge sum} \\
  \end{array}
$$

## mathematics/topoi

A topos supports logic and sheaves. The modules run from a coverage and a Grothendieck topology
through an elementary topos and a Grothendieck topos, then cohesive and (∞,1)-toposes, with coverings,
smooth sets, and the étale topos of a scheme.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{brouwer.anders} & \textrm{retractions and the shape of a type, as the setting of...} \\
    \texttt{cohesive.anders} & \textrm{a cohesive system and a differential-cohesive system} \\
    \texttt{covering.anders} & \textrm{covering spaces and path lifting} \\
    \texttt{elementary.anders} & \textrm{a finitely complete cartesian closed category with a...} \\
    \texttt{etale\_topos.anders} & \textrm{formally etale ring homomorphisms and the etale topos...} \\
    \texttt{grothendieck.anders} & \textrm{a category equivalent to the sheaves of sets on a...} \\
    \texttt{higher.anders} & \textrm{object classifiers and descent for an (-inf,1)-topos} \\
    \texttt{pythagor.anders} & \textrm{the classifying toposes of the Pythagorean interpretations} \\
    \texttt{sheaf.anders} & \textrm{a coverage, and a sheaf for which every matching...} \\
    \texttt{site.anders} & \textrm{a sieve and a Grothendieck topology, including the...} \\
    \texttt{smoothset.anders} & \textrm{a smooth set: sets of probes, restriction, smooth...} \\
  \end{array}
$$

## spheres/chromatic

Хроматична теорія.

* `spheres/chromatic/cyclotomic.anders`
* `spheres/chromatic/descent.anders`
* `spheres/chromatic/equi.anders`
* `spheres/chromatic/height.anders`
* `spheres/chromatic/nilpotence.anders`
* `spheres/chromatic/redshift.anders` — Хроматичний принцип червоного зсуву Ausoni і Rognes.
* `spheres/chromatic/Tn.anders`

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{Tn.anders} & \textrm{Tn} \\
    \texttt{cyclotomic.anders} & \textrm{cyclotomic} \\
    \texttt{descent.anders} & \textrm{descent} \\
    \texttt{equi.anders} & \textrm{equi} \\
    \texttt{height.anders} & \textrm{height} \\
    \texttt{nilpotence.anders} & \textrm{nilpotence} \\
    \texttt{redshift.anders} & \textrm{redshift} \\
  \end{array}
$$

## spheres/comb

Wu / Bartholdi лінія.

* `spheres/comb/bartholdi.anders`
* `spheres/comb/braids.anders`
* `spheres/comb/derived_functors.anders`
* `spheres/comb/dimension.anders`
* `spheres/comb/nontrivial.anders`
* `spheres/comb/patterns.anders`
* `spheres/comb/wu.anders`

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{bartholdi.anders} & \textrm{bartholdi} \\
    \texttt{braids.anders} & \textrm{braids} \\
    \texttt{derived.anders} & \textrm{derived} \\
    \texttt{dimension.anders} & \textrm{dimension} \\
    \texttt{nontrivial.anders} & \textrm{nontrivial} \\
    \texttt{patterns.anders} & \textrm{patterns} \\
    \texttt{wu.anders} & \textrm{wu} \\
  \end{array}
$$

## spheres/comp

* `spheres/comp/exotic_spheres.anders`
* `spheres/comp/machine.anders`
* `spheres/comp/mervaire.anders`
* `spheres/comp/stable_stems.anders`
* `spheres/comp/toda.anders`
* `spheres/comp/unstable.anders`

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{exotic.anders} & \textrm{exotic} \\
    \texttt{jhom.anders} & \textrm{jhom} \\
    \texttt{machine.anders} & \textrm{machine} \\
    \texttt{mervaire.anders} & \textrm{mervaire} \\
    \texttt{toda.anders} & \textrm{toda} \\
    \texttt{unstable.anders} & \textrm{unstable} \\
  \end{array}
$$

## spheres/eq

Еквіваріантна спектральна теорія.

* `spheres/eq/genuine.anders`
* `spheres/eq/geometric.anders`
* `spheres/eq/keq.anders`
* `spheres/eq/mackey.anders`
* `spheres/eq/rog.anders`
* `spheres/eq/tambara.anders`

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{genuine.anders} & \textrm{genuine} \\
    \texttt{geometric.anders} & \textrm{geometric} \\
    \texttt{keq.anders} & \textrm{keq} \\
    \texttt{mackey.anders} & \textrm{mackey} \\
    \texttt{rog.anders} & \textrm{rog} \\
    \texttt{tambara.anders} & \textrm{tambara} \\
  \end{array}
$$

## spheres/higher

∞-категорії, вища алгебра.

* `spheres/higher/cobordism.anders`
* `spheres/higher/derived.anders`
* `spheres/higher/factorization.anders`
* `spheres/higher/infty.anders`
* `spheres/higher/lurie.anders`
* `spheres/higher/operads.anders`
* `spheres/higher/spectra.anders`

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{cobordism.anders} & \textrm{cobordism} \\
    \texttt{derived.anders} & \textrm{derived} \\
    \texttt{factorization.anders} & \textrm{factorization} \\
    \texttt{infty.anders} & \textrm{infty} \\
    \texttt{lurie.anders} & \textrm{lurie} \\
    \texttt{operads.anders} & \textrm{operads} \\
    \texttt{spectra.anders} & \textrm{spectra} \\
  \end{array}
$$

## spheres/k

Топологічна К-Теорія.

* `spheres/k/filtered.anders`
* `spheres/k/hermitian.anders`
* `spheres/k/motivic_k.anders`
* `spheres/k/negative.anders`
* `spheres/k/spectra.anders`
* `spheres/k/stacks.anders`
* `spheres/k/waldhausen.anders`

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{filtered.anders} & \textrm{filtered} \\
    \texttt{hermitian.anders} & \textrm{hermitian} \\
    \texttt{motivic.anders} & \textrm{motivic} \\
    \texttt{negative.anders} & \textrm{negative} \\
    \texttt{spectra.anders} & \textrm{spectra} \\
    \texttt{stacks.anders} & \textrm{stacks} \\
    \texttt{waldhausen.anders} & \textrm{waldhausen} \\
  \end{array}
$$

## spheres/motivic

Мотивні гомотопії.

* `spheres/motivic/A1.anders`
* `spheres/motivic/adams.anders`
* `spheres/motivic/ctau.anders`
* `spheres/motivic/fields.anders`
* `spheres/motivic/mmf.anders`
* `spheres/motivic/slices.anders`
* `spheres/motivic/stems.anders`

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{A1.anders} & \textrm{A1} \\
    \texttt{adams.anders} & \textrm{adams} \\
    \texttt{ctau.anders} & \textrm{ctau} \\
    \texttt{fields.anders} & \textrm{fields} \\
    \texttt{mmf.anders} & \textrm{mmf} \\
    \texttt{slices.anders} & \textrm{slices} \\
    \texttt{stems.anders} & \textrm{stems} \\
  \end{array}
$$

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

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{KH.anders} & \textrm{KH} \\
    \texttt{TC.anders} & \textrm{TC} \\
    \texttt{THH.anders} & \textrm{THH} \\
    \texttt{equivariant.anders} & \textrm{equivariant} \\
    \texttt{ku.anders} & \textrm{ku} \\
    \texttt{perfectoid.anders} & \textrm{perfectoid} \\
    \texttt{redshift.anders} & \textrm{redshift} \\
    \texttt{syntomic.anders} & \textrm{syntomic} \\
  \end{array}
$$

## stacks/cohomology

Cohomology of schemes records sheaf, coherent, étale, crystalline, pro-étale,
de Rham, Hodge, syntomic, ℓ-adic, rigid, and Weil invariants.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{basechange.anders} & \textrm{proper base change and compactly supported pushforward...} \\
    \texttt{coherent.anders} & \textrm{coherent cohomology and Serre vanishing as data} \\
    \texttt{crystalline.anders} & \textrm{divided powers and the crystalline site} \\
    \texttt{derham.anders} & \textrm{the algebraic de Rham complex and the Hodge filtration} \\
    \texttt{etale.anders} & \textrm{etale morphisms and the small etale site of a scheme} \\
    \texttt{filtration.anders} & \textrm{connection pairings, Griffiths transversality of jet...} \\
    \texttt{fundamental.anders} & \textrm{the etale fundamental group} \\
    \texttt{hodge.anders} & \textrm{a Hodge filtration and complex conjugation} \\
    \texttt{ladic.anders} & \textrm{-adic coefficients} \\
    \texttt{period.anders} & \textrm{2x2 1-motive period matrices, the Gauss-Manin...} \\
    \texttt{pro\_etale.anders} & \textrm{the pro-etale topology and continuous cohomology} \\
    \texttt{rigid.anders} & \textrm{rigid coefficients and restriction} \\
    \texttt{sheaf.anders} & \textrm{abelian sheaves and the ech complex} \\
    \texttt{syntomic.anders} & \textrm{syntomic coefficients} \\
    \texttt{weil.anders} & \textrm{the axioms of a Weil cohomology} \\
  \end{array}
$$

## stacks/commutative

Commutative algebra is the theory of rings and their ideals, from localization,
dimension, and differentials through Galois theory to almost rings, Witt vectors, and p-divisible groups.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{almost.anders} & \textrm{an almost ring, a ring with an ideal of almost-zero...} \\
    \texttt{differentials.anders} & \textrm{derivations and Kahler differentials} \\
    \texttt{dualizing.anders} & \textrm{dualizing modules} \\
    \texttt{f1.anders} & \textrm{a scheme over the field with one element, as a...} \\
    \texttt{flatness.anders} & \textrm{faithfully flat algebras} \\
    \texttt{galois.anders} & \textrm{Galois extensions and the Brauer group} \\
    \texttt{henselian.anders} & \textrm{Henselian and strictly Henselian local rings} \\
    \texttt{ideal.anders} & \textrm{ideal} \\
    \texttt{local\_ring.anders} & \textrm{units in a commutative ring, the sum criterion for a...} \\
    \texttt{localization.anders} & \textrm{multiplicative sets, localization, the maximal-ideal...} \\
    \texttt{noetherian.anders} & \textrm{Noetherian and Artinian rings, and Krull dimension} \\
    \texttt{padic.anders} & \textrm{2-adic arithmetic, inverse limits, Kummer image...} \\
    \texttt{pdivisible.anders} & \textrm{a p-divisible group, as a tower of levels} \\
    \texttt{powers.anders} & \textrm{divided-power ideals} \\
    \texttt{regular.anders} & \textrm{regular sequences, depth, and Cohen-Macaulay rings} \\
    \texttt{rig.anders} & \textrm{Tate algebras and affinoid algebras} \\
    \texttt{spectrum.anders} & \textrm{the prime spectrum and the Zariski topology} \\
    \texttt{square\_zero.anders} & \textrm{a square-zero ideal and the unique-lifting property of...} \\
    \texttt{valuation.anders} & \textrm{valuation rings, discrete valuation rings, and completion} \\
    \texttt{witt.anders} & \textrm{Witt vectors, with ghost components and Verschiebung} \\
  \end{array}
$$

## stacks/deformations

Deformation theory studies how a geometric object moves in a family: square-zero thickenings,
predeformations, Schlessinger's conditions, obstructions, Artin approximation, and derived thickenings.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{artin.anders} & \textrm{formal objects and Artin algebraization as data} \\
    \texttt{derived\_def.anders} & \textrm{a classical point, its derived thickenings, and an...} \\
    \texttt{obstructions.anders} & \textrm{obstruction theories for lifts of modules} \\
    \texttt{predeformation.anders} & \textrm{Artinian local algebras and predeformation functors} \\
    \texttt{schlessinger.anders} & \textrm{Schlessinger's conditions and versal hulls as data} \\
    \texttt{thickenings.anders} & \textrm{square-zero extensions} \\
  \end{array}
$$

## stacks/derived

Derived geometry replaces rings by complexes and spectra: shifts, cones, the derived category,
perfect complexes, the cotangent complex, derived varieties, spectral rings, and mirror pairs.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{abelian.anders} & \textrm{short exact sequences and the snake lemma as data} \\
    \texttt{cat.anders} & \textrm{the derived category as roofs of quasi-isomorphisms} \\
    \texttt{complexes.anders} & \textrm{homotopies of cochain maps and mapping cones} \\
    \texttt{cotangent.anders} & \textrm{the naive cotangent complex} \\
    \texttt{dg\_scheme.anders} & \textrm{a dg-scheme: a scheme with a differential...} \\
    \texttt{duality.anders} & \textrm{dualizing complexes and Grothendieck-Serre duality as data} \\
    \texttt{mirror.anders} & \textrm{a mirror pair, comparing a Fukaya carrier with a...} \\
    \texttt{perfect.anders} & \textrm{perfect complexes and K-injective complexes} \\
    \texttt{qcoh.anders} & \textrm{the derived category of quasi-coherent sheaves} \\
    \texttt{spectral.anders} & \textrm{a spectral ring} \\
    \texttt{triangulated.anders} & \textrm{triangulated categories and exact functors} \\
    \texttt{variety.anders} & \textrm{simplicial commutative rings and derived intersections} \\
  \end{array}
$$

## stacks/schemes

Scheme theory is the geometry of rings: affine and projective schemes, morphisms, divisors,
blow-ups, formal schemes, group schemes, and ind-schemes.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{affine.anders} & \textrm{affine schemes and the Spec/Gamma adjunction} \\
    \texttt{blowup.anders} & \textrm{blow-ups and the exceptional divisor} \\
    \texttt{divisors.anders} & \textrm{invertible sheaves and Cartier divisors} \\
    \texttt{formal.anders} & \textrm{formal schemes and the theorem on formal functions as data} \\
    \texttt{group.anders} & \textrm{group schemes and the additive and multiplicative groups} \\
    \texttt{indscheme.anders} & \textrm{an ind-scheme, as a tower of schemes} \\
    \texttt{limits.anders} & \textrm{filtered limits of rings and schemes} \\
    \texttt{morphisms.anders} & \textrm{closed immersions, separated morphisms, and finite...} \\
    \texttt{proj.anders} & \textrm{graded rings and projective space} \\
    \texttt{rr.anders} & \textrm{Riemann-Roch theorem for curves, HRR, and GRR} \\
    \texttt{schemes.anders} & \textrm{glueing of schemes and the valuative criteria} \\
  \end{array}
$$

## stacks/sites

A site is a category with coverings. The modules run from a pretopology through the Zariski,
étale, smooth, fppf, and fpqc topologies to sheaves, modules, and stacks in groupoids.
The Nisnevich site lives with geometry.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{effective.anders} & \textrm{effective faithfully flat descent for modules} \\
    \texttt{etale.anders} & \textrm{the etale site} \\
    \texttt{fppf.anders} & \textrm{the fppf site} \\
    \texttt{fpqc.anders} & \textrm{fpqc covers and faithfully flat descent} \\
    \texttt{gerbe.anders} & \textrm{categories fibered in groupoids, stacks, and gerbes} \\
    \texttt{gluing.anders} & \textrm{Artin gluing of toposes} \\
    \texttt{grothendieck.anders} & \textrm{Grothendieck pretopologies} \\
    \texttt{hypercover.anders} & \textrm{ech nerves and hypercovers} \\
    \texttt{modules.anders} & \textrm{ringed sites and sheaves of modules} \\
    \texttt{sheafification.anders} & \textrm{sheafification and points of a site} \\
    \texttt{smooth.anders} & \textrm{the smooth site} \\
    \texttt{topoi.anders} & \textrm{geometric morphisms and locally ringed sites} \\
    \texttt{zariski.anders} & \textrm{the Zariski site} \\
  \end{array}
$$

## stacks/spaces

Algebraic spaces and algebraic stacks are the quotients of schemes by étale and smooth groupoids,
together with their morphisms, sheaves, and moduli.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{adequate.anders} & \textrm{quasi-coherent modules on an algebraic stack} \\
    \texttt{artin.anders} & \textrm{Artin's representability axioms} \\
    \texttt{dm.anders} & \textrm{a Deligne-Mumford atlas} \\
    \texttt{groupoids.anders} & \textrm{groupoid schemes and equivalence relations} \\
    \texttt{moduli.anders} & \textrm{quotient stacks and coarse moduli spaces} \\
    \texttt{quot.anders} & \textrm{Quot, Hilbert, and Grassmann functors} \\
    \texttt{spaces.anders} & \textrm{Etale equivalence relations, algebraic spaces, morphisms} \\
    \texttt{stacks.anders} & \textrm{algebraic stacks and a Deligne-Mumford atlas as data} \\
  \end{array}
$$

## stacks/varieties

A variety is an integral scheme of finite type over a field.
The modules add curves, surfaces, cycles, abelian varieties, and arithmetic.

$$
  \begin{array}{ll}
    \textbf{Module} & \textbf{Description} \\
    \hline
    \texttt{abelian\_var.anders} & \textrm{an abelian variety as a commutative group of points} \\
    \texttt{arithmetic.anders} & \textrm{adeles, cyclotomic extensions, and Drinfeld modules} \\
    \texttt{chow.anders} & \textrm{algebraic cycles and Chow groups} \\
    \texttt{curves.anders} & \textrm{algebraic curves, genus, and stable curves} \\
    \texttt{residue.anders} & \textrm{formal Laurent series, simple-pole residues, and...} \\
    \texttt{resolution.anders} & \textrm{resolution of surface singularities} \\
    \texttt{schanuel.anders} & \textrm{Modal-HTS \& Stacks bridge connecting...} \\
    \texttt{semistable.anders} & \textrm{semistable reduction} \\
    \texttt{surfaces.anders} & \textrm{algebraic surfaces and the intersection form} \\
    \texttt{varieties.anders} & \textrm{varieties over a field and their function fields} \\
  \end{array}
$$
