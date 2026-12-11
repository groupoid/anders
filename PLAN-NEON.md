# Plan: Full `experiments/` Compilation

## Current Baseline (3s per-file budget)

| File | Status | Time | Notes |
| --- | --- | --- | --- |
| [book.anders](file:///Users/tonpa/depot/groupoid/anders/library/book.anders) | PASS | `2.02s` | Zero axioms, full library green |
| [closed_nat.anders](file:///Users/tonpa/depot/groupoid/anders/experiments/closed_nat.anders) | PASS | `0.03s` | Includes `open-face-idp` |
| [tomjack.anders](file:///Users/tonpa/depot/groupoid/anders/experiments/tomjack.anders) | PASS | `0.32s` | `thing` 840 µs, `f4` 42 µs |
| [brunerie_bench.anders](file:///Users/tonpa/depot/groupoid/anders/experiments/brunerie_bench.anders) | TIMEOUT | `>3.0s` | Passes through `check_hopf_1'` (`360 µs`); stalls on `check_hopf_1` |
| [new_brunerie.anders](file:///Users/tonpa/depot/groupoid/anders/experiments/new_brunerie.anders) | TIMEOUT | `>3.0s` | Single-layer probes pass (`<0.5 ms`); stalls on `beta3'` and `beta3` |

---

## Phase 1 — Unblock [brunerie_bench.anders](file:///Users/tonpa/depot/groupoid/anders/experiments/brunerie_bench.anders) (`check_hopf_1`..`check_hopf_0`)

**Root cause:** `surfS2` uses `pcomp` + `sym meridLoopS2-base`, so transporting backward across `H1` invokes `vsnd (vsnd f1)` on `mu (loopS1 @ i)`. Because `mu` in [hopf.anders](file:///Users/tonpa/depot/groupoid/anders/library/mathematics/homotopy/hopf.anders) is defined via `equivPath` (`lemSig` + `propIsEquiv`), projecting its inverse forces `propIsEquiv` (~38k `homcom`s / 8.4M `eval`s).

**Steps:**
1. **Kernel sharing & `VGlue` fast-path** in [check.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/check.ml):
   - Short-circuit `is_idEquiv a (vsnd f1)` -> `mid` in `VGlue` `transport` and `transport_internal` so `idEquiv` faces never invoke `idIsEquiv`.
   - Preserve physical sharing in `act` for `VLazySnd` when `rho` is empty or does not intersect `u` / `s2`, preventing cache thrashing in `app_cache` and `conv_cache`.
2. **Direct inverse for `mu`** (in [hopf.anders](file:///Users/tonpa/depot/groupoid/anders/library/mathematics/homotopy/hopf.anders), if kernel optimizations alone do not bring `propIsEquiv` under 3s):
   - Define `mu` via `isoToEquiv` using the explicit inverse rotation `rot⁻¹` (or `sym S¹ x x (rot x)`), keeping the exact same type `Π (x : S¹), equiv S¹ S¹` so backward `ua` transport computes `rot⁻¹` directly in microseconds instead of inverting via `propIsEquiv`.
3. **Gate:** `brunerie_bench.anders` passes all 4 Hopf degrees (`+1`, `+2`, `-2`, `0`) under 3s, and `book.anders` remains green.

---

## Phase 2 — Unblock `dbl-plus2` and `beta3'` in [new_brunerie.anders](file:///Users/tonpa/depot/groupoid/anders/experiments/new_brunerie.anders)

**Root cause:** Composing the second `sigmaS2` applies `plus2 (g2inc S² (surfS2' @ i @ j))` to `mid = VBase (S³, S², surfS2' @ i @ j)`. Unlike `mid = northS2`, this hits `surfc` (`S2-elim-set`) on the 2-cell `surfS2'`, which evaluates `is2Groupoid-g2Trunc S²` (`is2Groupoid-from-loop3` / `discS3-loop3-contr`) and triggers ~4–6M `eval` steps (`∘` / `ind₂` / nested `PathP` compositions).

**Steps:**
1. **Profile the exact call chain of `dbl-plus2`** (isolated from `Glue`/`idtoeqv`):
   - Capture the top callers inside `S2-elim-set` / `is2Groupoid-from-loop3` / `discS3-loop3-contr` under a 1.5s budget to see why `beta3'` burns ~4M `eval`s with only `11` `homcom`s.
2. **Deferred `PathP` `homcom` without `act0` re-wrapping** in [check.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/check.ml):
   - Defer `homcom` on `VPathP` cleanly so `act rho` updates the deferred faces directly instead of re-entering `hcomp` and stacking `VLam (VI, ... walk (act0 ...) ...)` layers.
   - Add a `comp` fast-path when `r = 1` or when `u` is empty (`VSystem System.empty`), skipping `walk ~eager:true (transport ...)` before calling `homcom`.
3. **Memoize / avoid redundant `eval` in `VIndCoequ` / `VIndDisc` / `app_cache`**:
   - Check `app_cache` hit rate on `dbl-plus2` and fix any hash collisions or fresh-name allocations (`freshName`) that defeat `app_cache` and `transport_cache` during `S2-elim-set` / `is2Groupoid-from-loop3`.
4. **Gate:** `dbl-plus2-spec` (`+2`) and `beta3'` + `beta3'-spec` pass under 3s, and `book.anders` + `tomjack.anders` + `brunerie_bench.anders` remain green.

---

## Phase 3 — Unblock `beta3`, `left-sym`, `right-sym`, and All 4 Brunerie Specs

**Root cause:** `eta3`, `eta3Lsym`, and `eta3Rsym` use `sym S³ northS3 northS3 (sigmaS2 ...)`, which performs backward `ua` transport through `g2S2-eqv-g2S2`. Currently `g2S2-eqv-g2S2` builds its `isEquiv` proof with `S2-elim-set ... propIsEquiv`, which is expensive to invert.

**Steps:**
1. **Verify backward `ua` transport through `g2S2-eqv-g2S2`:**
   - First test whether Phase 2's kernel fixes already make `single-bwd` (`-1`) and `beta3` (`+2`) check under 3s.
   - If `S2-elim-set ... propIsEquiv` is still the bottleneck on backward `ua`, either add a `g2S2-eqv-g2S2` `isoToEquiv` construction using `plus2` with the inverse element (standard in cubical Brunerie proofs) or optimize `propIsEquiv` fiber contraction in the kernel.
2. **Gate:** All 4 Brunerie goals in [new_brunerie.anders](file:///Users/tonpa/depot/groupoid/anders/experiments/new_brunerie.anders) (`beta3-spec`, `beta3'-spec`, `left-sym-spec`, `right-sym-spec`) pass under 3s.

---

## Phase 4 — Final Verification Gate

Run all checks with a 3s per-file cap and zero axioms:
- `dune exec anders check library/book.anders`
- `dune exec anders check experiments/closed_nat.anders`
- `dune exec anders check experiments/tomjack.anders`
- `dune exec anders check experiments/brunerie_bench.anders`
- `dune exec anders check experiments/new_brunerie.anders`
- `grep -rn "^axiom " library/ experiments/` returns empty.

-----------------------

Completed the first set of Phase 1 kernel and library improvements while keeping `library/book.anders` and `encodeLoopPos` green and faster:

### Changes Applied
1. **[hopf.anders](file:///Users/tonpa/depot/groupoid/anders/library/mathematics/homotopy/hopf.anders)**:
   - Replaced `mu`'s `equivPath`/`propIsEquiv` definition with explicit `mu-fwd`, `mu-bwd`, `mu-sec`, `mu-ret`, and `isoToEquiv`, so backward `ua` transport through `mu` computes `rot y @ -i` directly without forcing `propIsEquiv`.
2. **[check.ml](file:///Users/tonpa/depot/groupoid/anders/src/ocaml/kernel/check.ml)**:
   - Short-circuited `is_idEquiv a (vsnd f1)` in `VGlue` `transport` and `transport_internal`.
   - Fixed `let b = act0 i vone a` (was `act0 i vone p`, which ran `homcom` on `VGlue` instead of its base `A(i/1)`), and added the exact `chi = 1` (`System.mem Env.empty u1`) fast-path in `VGlue` `transport_internal` (returning `a1` directly when `is_idEquiv b w`).
   - Guarded the `VGlue` `e0`/`e1` shortcut when `phi = 0` and other faces exist (`has_other`) with `is_idEquiv a (vsnd f1)`, so `pcomp` faces are not dropped while `encodeLoopPos` stays fast.
   - Switched `homcom` on `VKan`, `comp`, and `VIndNat`/`VIndCoequ`/`VIndDisc` on `VHComp` from `walk ~eager:true` to lazy `walk ~extra:...` with sound support supersets.

### Verification (3s per-file cap)
- [book.anders](file:///Users/tonpa/depot/groupoid/anders/library/book.anders): **PASS** (`1.75s`, down from `2.36s`; `encodeLoopPos` green, zero axioms)
- [closed_nat.anders](file:///Users/tonpa/depot/groupoid/anders/experiments/closed_nat.anders): **PASS** (`0.03s`)
- [tomjack.anders](file:///Users/tonpa/depot/groupoid/anders/experiments/tomjack.anders): **PASS** (`0.31s`)
- [brunerie_bench.anders](file:///Users/tonpa/depot/groupoid/anders/experiments/brunerie_bench.anders):
  - `hopfLoop-ua` (`107–122 µs`), `check_hopfLoop_ua`, `hopfLoop-direct` (`214–294 µs`), `check_hopfLoop_direct`, `check_hopf_direct`, and `check_hopf_1'` (`280 µs`) all **PASS**.
  - `check_hopf_1` (`surfS2`, 3 nested `pcomp`s) still times out (`>3s`): `VGlue` `transport_internal` eagerly forces all faces (`System.map force_face s`, `ts`, `lift ts`), triggering repeated `S1-ind` evaluations across nested `VGlue` faces.
- [new_brunerie.anders](file:///Users/tonpa/depot/groupoid/anders/experiments/new_brunerie.anders):
  - Passes through `test_g9`/`posZ`/`negZ`; `beta3'` still times out (`>3s`) on `dbl-plus2` (`surfc` / `S2-elim-set` -> `is2Groupoid-g2Trunc`).

Say **"continue"** to proceed with making `VGlue` `transport_internal` faces lazy (to unblock `check_hopf_1`..`check_hopf_0`) and then Phase 2 (`dbl-plus2` / `beta3'`).
