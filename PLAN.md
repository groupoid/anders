I cloned and analyzed András Kovács’ [`cctt`](https://github.com/AndrasKovacs/cctt) (around 7.4k LOC of Haskell) alongside Anders’ OCaml CCHM kernel ([check.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/check.ml), [term.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/term.ml), [formula.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/formula.ml) — 2.7k LOC).

**Short answer:** **Yes — it is realistic for Anders (native OCaml) to match and beat `cctt` on closed cubical computation (including both Brunerie numbers in `new_brunerie.cctt`).** OCaml’s strict-by-default memory model has *lower* per-step overhead than GHC Haskell, **provided** we adopt 5 specific algorithmic techniques from `cctt` (adapted to CCHM) that currently cause exponential blowups in standard CCHM evaluators like Agda and Anders.

## 1. Side-by-Side Architecture Comparison: Anders (CCHM) vs. `cctt` (Cartesian CTT)

| Dimension | Anders (OCaml CCHM) | `cctt` (Haskell Cartesian CTT) | Performance Impact |
| :--- | :--- | :--- | :--- |
| **Cubical flavor** | **De Morgan (CCHM)**: `I` has `0`, `1`, `∧`, `∨`, `¬` (connections + reversals). | **Cartesian (ABCFHL-style)**: `I` has only `0`, `1`, `IVar` (packed into a single 64-bit `Word` in [Interval.hs](file:///Users/tonpa/.gemini/antigravity/brain/fa8d1374-207e-461a-a4e1-6aea330456a5/scratch/cctt/src/Cubical/Interval.hs#L16)). | CCHM has **cheaper `sym`/`conn`** (definitional `¬i`, `i∧j`, `i∨j`), whereas Cartesian needs `hcom` for `sym` — **an advantage for Anders!** |
| **Cofibrations & Systems** | Full DNF face lattice (`Map` of `Conjunction`s, `Set` of `Disjunction`s in [formula.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/formula.ml#L5-L11)); systems are eager `System.t` maps. | **No disjunctions** in user syntax (split into separate branches); cofibrations are simple `i = j` / `i = 0/1` bitset-backed union-find; systems are **lazy** (`BindCofLazy` / `BindILazy` in [CoreTypes.hs](file:///Users/tonpa/.gemini/antigravity/brain/fa8d1374-207e-461a-a4e1-6aea330456a5/scratch/cctt/src/CoreTypes.hs#L254-L263)). | **Huge win for `cctt`:** lazy systems avoid ever forcing unused system faces. |
| **Interval Substitution** | **Eager recursive `act`** ([check.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/check.ml#L1100-L1155)) mitigated by `get_support` + 2-way `act_cache`. | **Delayed explicit `VSub Val Sub`** ([CoreTypes.hs](file:///Users/tonpa/.gemini/antigravity/brain/fa8d1374-207e-461a-a4e1-6aea330456a5/scratch/cctt/src/CoreTypes.hs#L281)) with O(1) composition, pushed down lazily only on `frc` (head-normal forcing). | **Huge win for `cctt`:** `act` in Anders destroys sharing when hitting closures or deep terms; `VSub` preserves sharing and coalesces consecutive substitutions. |
| **Closures** | **HOAS** (`ident * (value -> value)` in [term.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/term.ml#L27)): `act` wraps closures in new OCaml closures (`fun x_val -> act ... (b x_val)`), stacking wrappers! | **Defunctionalized closures** (`CEval`, `CSplit`, `CCoePi`, `CHComPi`, etc. in [CoreTypes.hs](file:///Users/tonpa/.gemini/antigravity/brain/fa8d1374-207e-461a-a4e1-6aea330456a5/scratch/cctt/src/CoreTypes.hs#L385-L408)) carrying explicit `(Sub, Env, Tm)`. | **Major win for `cctt`:** substituting a closure just composes its `Sub` in O(1) instead of allocating nested closure chains. |
| **Strict Inductive `hcom`** | **Forces every face** of `u` via `System.for_all (fun _ v -> isSucc v) u` ([check.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/check.ml#L715-L732)). | **Closed-evaluation shortcut** ([Core.hs](file:///Users/tonpa/.gemini/antigravity/brain/fa8d1374-207e-461a-a4e1-6aea330456a5/scratch/cctt/src/Core.hs#L1080-L1087)): when `Γ₀` is empty (`dom == 0`), by canonicity if the base is `suc b`, **never inspect the system** — just wrap faces lazily in metatheoretic `pred` (`hcomind0sp`), or return `b` directly for `ℕ`/`ℤ`/`Bool`! | **THE #1 reason `cctt` beats Agda by 1000x+** on Brunerie numbers: eliminates exponential multi-dimensional face-tree explosion. |
| **Unfolding** | Lazy by-need globals (`Lazy` ref), but once evaluated, fully unfolded in `conv`. | **Delayed unfolding `VUnf DefInfo Frozen ~Val`** ([CoreTypes.hs](file:///Users/tonpa/.gemini/antigravity/brain/fa8d1374-207e-461a-a4e1-6aea330456a5/scratch/cctt/src/CoreTypes.hs#L287)): keeps both the unexpanded head and lazy unfolded value; `conv` checks head equality first. | Big win during type-checking large homotopy files (avoids unfolding definitions during conversion). |
| **`Glue` Equivalences** | Contractible-fibers `isEquiv` (standard CCHM). | **Half-adjoint equivalences** (`f⁻¹, linv, rinv, coh` — Evan Cavallo) with unfolded/optimized `coe Glue` ([Core.hs](file:///Users/tonpa/.gemini/antigravity/brain/fa8d1374-207e-461a-a4e1-6aea330456a5/scratch/cctt/src/Core.hs#L749-L910)). | Smaller `coe Glue` and `coeIsEquiv` terms (constant factor, but compounds under nested univalence). |
| **HITs** | Fixed primitives: `coequ` + `disc` (encodes $S^1, S^2, \text{Susp}, \text{join}, \text{Trunc}$ via compositions of `coequ`/`disc`). | **Native parameterized HITs** (`S¹`, `S²`, `join`, `Susp`, `sTrunc`, `gTrunc`, `g2Trunc` directly as `VHTyCon`/`VHDCon`). | **Important benchmark factor:** encoding `sTrunc`/`gTrunc`/`join` through `disc`/`coequ` adds extra indirection layers compared to native HIT constructors unless optimized. |

## 2. The Two Brunerie Numbers in `tests/new_brunerie.cctt`

In [new_brunerie.cctt](file:///Users/tonpa/.gemini/antigravity/brain/fa8d1374-207e-461a-a4e1-6aea330456a5/scratch/cctt/tests/new_brunerie.cctt#L960-L1008), the two variations are:

- **`beta3'` (`= -1`, 0.56 ms in `cctt`, computes in Agda):** uses `η₃'` where `push a b i` is `σ (S¹xS¹toS² a b) ∙ σ (S¹xS¹toS² a b)`.
- **`beta3` (`= +2`, 21 ms in `cctt`, times out / OOMs in Agda):** uses `η₃` where `push a b i` is `(σ (S¹xS¹toS² a b))⁻¹ ∙ (σ (S¹xS¹toS² a b))⁻¹`.
- Plus **`left-sym` (`= 0`, 11.4 ms)** and **`right-sym` (`= 0`, 10 ms)** using one `⁻¹`.

**Why `beta3` kills Agda (and naive CCHM) while `cctt` does it in 21 ms:**
1. The extra path inversions `⁻¹` (and compositions `∙`) introduce extra layers of `hcom` / `transp` over `g2Trunc`/`gTrunc`/`sTrunc` and `ℤ` (via `codeTruncS¹` / `helix`, which uses univalence → `Glue`).
2. When reducing the final `ℤ` value (`g10 (g9 ...)`), **Agda and Anders eagerly evaluate ALL faces of every `hcom` on `ℕ`/`ℤ`** (`System.for_all isSucc u`). Because each `hcom` has 2–4 faces and each face contains nested `hcom`/`Glue` terms, eagerly forcing all faces causes an **exponential $O(2^d)$ / $O(4^d)$ blowup** in the cube dimension $d$.
3. In `cctt`, because `beta3` is a **closed** term (`Γ₀ = ∅`), `hcom` on `ℤ`/`ℕ` **never touches a single face of the system** — it only evaluates the base! And because systems are lazy (`BindCofLazy`/`BindILazy`) and interval substitutions are delayed (`VSub`), those dead faces are **never even allocated or forced**.

*(Bonus for Anders: in CCHM, path inversion `sym` is literally `<i> p @ -i` — zero `hcom`s! So in CCHM, `η₃` doesn't even pay Cartesian CTT's `hcom` penalty for `⁻¹`!)*

## 3. Fair Comparison Plan

To make the comparison **100% fair** (same machine, same mathematical definitions, no hidden shortcuts):

1. **Build `cctt` locally** via `stack build` (we verified `/usr/local/bin/stack` is installed) and measure `new_brunerie.cctt` (with `beta3'-spec`, `beta3-spec`, `left-sym-spec`, `right-sym-spec` uncommented) on this exact Mac.
2. **Port `new_brunerie.cctt` to Anders** (`tests/new_brunerie.anders` or `library/bench/new_brunerie.anders`) using the exact same pipeline `g10 ∘ g9 ∘ g8 ∘ f7 ∘ η₃` (and `η₃'`, `η₃Lsym`, `η₃Rsym`), checking:
   - `beta3' = -1` (definitional `idp ℤ`)
   - `beta3 = +2` (definitional `idp ℤ`)
   - `left-sym = 0`, `right-sym = 0`
   - Plus `brunerie_james_revised.cctt` and `entanglement.cctt` from `cctt/tests/`.
3. **Measure identically:**
   - Type-checking time of definitions (open evaluation)
   - Conversion/normalization time of `beta3'-spec` and `beta3-spec` (closed evaluation)
   - Peak RSS memory and GC time (`OCAMLRUNPARAM=v=0x400` vs GHC `+RTS -s`).

## 4. Concrete Roadmap for Anders to Beat `cctt`

Because **CCHM already beats Cartesian CTT on `sym` and connections** (no `hcom` needed for reversals/connections) and **native OCaml has no universal thunk overhead**, implementing these 5 targeted upgrades in `src/ocaml/kernel/` can make Anders **faster than `cctt`**:

### Phase 1: Closed-Evaluation `homcom` Shortcut + Lazy Systems (Biggest Win: ~100x–1000x on Brunerie)
- **Track closedness (`dom = 0`)**: pass a `closed : bool` flag (or check `Env.is_empty ctx.locals` + no fibrant free vars in `u0`).
- **Lazy system values**: change `VSystem of value System.t` to `VSystem of value Lazy.t System.t` (or thunked closures), so system branches are **only evaluated when a face becomes `1` (`orEq phi vone`)** or in open `conv`.
- **Closed `homcom` on strict discrete types (`VNat`, `VBool`, `VUnit`, `VEmpty`)**: when closed (no fibrant free variables), by CCHM canonicity:
  - `homcom VNat r i u u0` → immediately return `u0` (no `System.for_all`, no face forcing!).
  - Same for `VBool`, `VUnit`!
  - Even in `W`-types, use lazy projection on the faces instead of `System.for_all`.
  - *(Soundness check: this is 100% sound in closed fibrant contexts by canonicity of CCHM — every face agrees with the base at `i = 0` and `ℕ`/`Bool`/`Unit` are discrete!)*

### Phase 2: Defunctionalized Closures + Delayed Explicit Interval Substitution (`VSub`)
- Replace HOAS `clos = ident * (value -> value)` in [term.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/term.ml#L27) with a small defunctionalized `clos` ADT (`CEval of ctx * ident * exp`, `CTranspPi`, `CHCompPi`, etc.).
- Introduce `VSubst of subst * value` (O(1) delayed interval substitution, coalescing `VSubst s1 (VSubst s2 v) → VSubst (comp s1 s2) v`) and a `force` function that pushes `VSubst` down **one layer** only when matching on head constructors.
- This eliminates `act`’s recursive tree-copying, removes `get_support` overhead on every `act`, and preserves DAG sharing across `transp`/`homcom`.

### Phase 3: Packed Integer Interval Variables & Fast Cofibrations
- Replace `Ident (string, int64)` + `Env` maps for interval variables with compact `int` de Bruijn levels + 64-bit bitset support masks (just like `cctt`’s `Word` intervals).
- Avoid rebuilding full DNF `Disjunction`/`Conjunction` sets on simple face formulas (`i = 0`, `i = 1`, `∂ i`) — fast-path atomic/conjunctive faces.

### Phase 4: Delayed Unfolding (`VUnf`) for Open Type-Checking
- Store globals as `VUnf of ident * value Lazy.t` so `conv` checks `id1 = id2` in O(1) before forcing the definition body — dramatically speeding up open type-checking of large homotopy libraries (like `new_brunerie` and `book.anders`).

### Phase 5: `Glue` Optimization & Native/Fast HITs
- Optimize `transp` on `VGlue` in [check.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/check.ml#L248) (unfold fiber `hcomp`s and avoid redundant `act`/fresh-variable allocations; optionally adopt half-adjoint `isEquiv` if desired, or keep CCHM `isContr` with specialized `idEquiv`/`ua` fast paths).
- Check whether `new_brunerie`’s HITs (`S¹`, `S²`, `join`, `Susp`, `sTrunc`/`gTrunc`/`g2Trunc`) suffer overhead from `coequ`/`disc` encoding vs. direct primitive `hcomp` rules, and optimize `VIndCoequ`/`VIndDisc` reduction accordingly.

### Recommended Next Steps

If you want to go ahead and execute this:
1. First, let's finish the 1-line fix in [real.anders](/Users/tonpa/depot/groupoid/anders/library/mathematics/analysis/real.anders) (so `book.anders` is 100% clean and axiom-free).
2. Then build `cctt` via `stack` to get exact baseline numbers for `beta3'` and `beta3` on this machine, port `new_brunerie` to Anders, and start implementing **Phase 1** (lazy systems + closed `homcom` shortcut) to measure the immediate speedup.

