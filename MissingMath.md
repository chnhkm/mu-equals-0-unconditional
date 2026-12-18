# Mathematics missing from Mathlib and Tau Ceti

Each entry gives what is needed and by which declaration of `Challenge.lean`, what the permitted
libraries already provide, and a proposed construction or proof strategy. I verified the
"already available" claims by compiling against the pinned revisions (Lean v4.37.0, Tau Ceti
`5eceea9`, Mathlib `b19a33d`). Every name used in `Challenge.lean` elaborated.

## A. Foundations about `E` and `f`

**A1. Modularity theorem (existence of `F` with `E.IsNewformOf F`).**
- Status: absent. TC's `IsNewformOf` docstring states explicitly that existence is not asserted.
- Role: only non-vacuity of every statement (all are `∀ F, E.IsNewformOf F → …`). No proof in the manuscript needs it, given `F`.
- Proposal: keep it as an explicit, documented external hypothesis object. Formalizing Wiles–BCDT is out of scope.

**A2. Integrality of modular symbols** (`exists_denominator`, `modSymRat_cast`).
- Needed: `∃ D > 0, ∀ x ∈ ℚ, D[x] ∈ ℤ`.
- Available: TC `cuspIntegral`; Manin's trick and finiteness (TC `ModularSymbols/Manin.lean`); the period map on modular symbols (`ModularSymbols/Period/Map.lean`).
- Missing:
  - Manin–Drinfeld (cuspidal divisor classes are torsion);
  - the modular parametrization `X₀(N) → E` with pull-back of the Néron differential equal to `c·2πi f dz`, `c ∈ ℚ^×` (the Manin constant);
  - the statement that the real period lattice of `E` contains `2 Re` of every period.
- Proposal, two steps:
  - (i) `[x]` has bounded denominator relative to the period `Ω_f^+` of `f`. Use Manin–Drinfeld for Γ₀(M), via Hecke operators `T_ℓ − ℓ − 1` killing Eisenstein classes, together with integrality of the `a_n`.
  - (ii) `Ω_f^+/Ω ∈ ℚ^×`. This step needs geometry (A1+), unless reformulated.
- **Possible smallest faithful correction if (ii) is out of reach:** none. The manuscript fixes the period `Ω` of `E`, and the μ-invariant genuinely depends on the normalization, up to a `p`-adic unit only for large `p`. Since changing the period by a nonzero rational changes μ at only finitely many `p`, the *main theorem* would be unchanged if `Ω` were replaced by `Ω_f^+`, but its formal statement would differ. This is recorded as a review option (Review question Q3).

**A3. `a_p` vs `L`-function coefficient** (`ap_eq_LFunction`).
- Available: TC `localPolynomial_eq_of_hasGoodReduction`; ML `eulerProduct`, `localEulerFactor`.
- Missing: the identification of the `p`-th coefficient of `eulerProduct` with the prime-`p` local factor. It also needs the adic completion at `p` of `ℚ` to be identified with `ℚ_[p]`, `ℤ_[p]` (`HeightOneSpectrum.adicCompletion ℚ p ≃ ℚ_[p]`).
- Proposal: use ML's `Rat.HeightOneSpectrum` / `Padic` comparison, if present; else build it by uniqueness of completions.

## B. `p`-adic L-functions

**B1. Mazur–Tate–Teitelbaum existence** (`exists_ordinaryInterpolant`).
- Available: TC `ofUnitCoordinates` (a measure on `ℤ_pˣ` from compatible finite-level data), `towerCoordinatesEquiv`, `amiceTransformEquivₐ`, `powerSeriesCoordinate` (`ℤ_p⟦T⟧ ≅ ℤ_p[[1+pℤ_p]]` for a generator), `characterIntegralAlgHom`.
- Missing: the distribution relation `Σ_{b mod p} [(a + b q)/(pq)] = a_p[a/q] − [a/(q/p)]`, from the Hecke relation `T_p f = a_p f` applied to `cuspIntegral`.
- Proposal:
  - Define the finite-level values `μ(a+p^nℤ_p) = α^{-n}[a/p^n] − α^{-n-1}[a/p^{n−1}]`. They are integral for `p ∤ D` and `α` a unit, and compatible by the distribution relation.
  - Build the measure with `ofUnitCoordinates`, push forward along `ℤ_pˣ → 1+pℤ_p`, and transport by `powerSeriesCoordinate`.
  - The interpolation follows from `characterIntegralAlgHom` and primitivity (the `[a/p^{j−1}]` term vanishes).

**B2. Pollack's signed series** (`exists_signedInterpolant`).
- Available:
  - TC `LocallyAnalyticDistribution.admissible` (order `r` distributions) and its Amice transform;
  - `signedControlPlus/Minus` (`ω_n^±`);
  - `Iwasawa.levelCoordinate`;
  - `lift_levelCoordinate_signedControl*_eq_zero_iff`.
- Missing:
  - the Vishik/Amice–Vélu extension (admissible finitely-additive distribution → locally analytic distribution);
  - the logarithms `log^±`;
  - Pollack's division theorem.
- Proposal: avoid analytic distributions; use the Kobayashi/Kim–Kurihara finite-level route.
  - With `a_p = 0` the Mazur–Tate elements satisfy `θ_{n+1} ≡ −θ_{n−1}` (mod `ω_n`-type relations). They are divisible by `ω̃_n^∓`.
  - The quotients form compatible families in `ℤ_p[T]/ω_n^±`. TC has `signedControlEquiv` for these quotients.
  - Their inverse limit is `L^±`. The interpolation identity at `ζ` of order `p^{j−1}` is then a finite computation.
  - This is also where review item R1 (the sign) gets checked formally.

**B3. Uniqueness** (`*_unique`).
- Available: ML `exists_isWeierstrassFactorization`; TC `exists_pow_mul_distinguished_mul_unit`.
- Proposal:
  - A nonzero `L` factors as `π^μ · unit · P`, with `P` distinguished.
  - Its values at `ζ−1`, for primitive `ζ` of order `p^n` with `n` large, are nonzero: `P` has finitely many roots, and the unit does not vanish in the disc.
  - The interpolation fixes `L(ζ−1)` for infinitely many `ζ` (nonzero factors: `α^j ≠ 0`, `Φ_{p^i}(ζ) ≠ 0` for `i < j−1`), and the difference of two interpolants vanishes there.

## C. Classical analytic number theory of `f`

**C1. Birch's formula** (`birch`), **C2. Fourier identities** (`fourier`).
- Available: TC `CuspForm.twist_apply` (`f⊗Φ = M⁻¹Σ_a 𝓕Φ(a) f(·+a/M)`); ML `IsPrimitive.fourierTransform_eq_inv_mul_gaussSum`, `CuspForm.Λ_eq_mellin`; TC `Λ_natCast_add_one`.
- Proposal: at `s = 1`, `L(1) = 2πΛ(1) = 2π∫_0^∞ f_χ(it)dt`. Expand `f_χ` through translates and exchange the finite sum with the integral. Take real parts using evenness of `χ` and `conj f(−\bar z) = f(z)` (real coefficients; TC `Newform` conjugation results).

**C3. Approximate functional equation for twists** (`afe`).
- Available: TC Fricke functional equation for newforms; `Newform.primitiveTwist`; mellin-cutoff kernels.
- Missing: the Atkin–Li theorem (for `(q,N) = 1`, `f⊗χ` is a newform of level `Nq²` with pseudo-eigenvalue `w_E χ(N) τ(χ)²/q`), and the contour shift.
- Proposal: prove `f⊗χ|W_{Nq²} = w χ(N)τ(χ)²/q · f⊗χ̄` directly from `twist_apply` and the matrix identities. Then split the Mellin integral at `t = 1/C`.

**C4. Deligne's bound** for weight 2 (used in `line_bound`, `lemma1_*`, `mix`, `individual`).
- Available: TC Hasse bound; `IsNewformOf` (coefficients equal those of `E` at almost all primes); bad-prime coefficient results; Hecke multiplicativity.
- Missing: the bound at the finitely many exceptional good primes. By strong multiplicity one these coefficients still equal `E`'s, but TC does not state equality at all primes.
- Proposal: prove `IsNewformOf → ∀ ℓ ∤ M, a_ℓ(F) = a_ℓ(E)` using multiplicity one plus Chebotarev-free arguments. If that fails, weaken to "almost all primes" and absorb the rest into constants (finitely many primes only change constants).

**C5. Rankin–Selberg asymptotic** `Σ_{n≤x}|λ_f(n)|² ≍ x` (`line_bound`, `mix`).
- Status: the lower bound needed by `mix` is isolated in `Solution.lean` as
  `rankinSelberg_lower : ∃ c > 0, ∃ x₀, ∀ x ≥ x₀, c log x ≤ Σ_{n ≤ x} |λ_f(n)|²/n`, for every
  newform of weight 2. Its proof is `sorry`, deferred by agreement. It is the only analytic input
  of (mix) besides `afe` and `line_bound`.
- Available: ML upper bound `Σ_{n<M}|a_n|² ≤ CM²` (`exists_sum_range_norm_sq_qExpansion_coeff_le`); TC residue identity (`tendsto_sub_one_mul_setIntegral_norm_sq_mul_im`).
- Missing: lower bound and asymptotic.
- Proposal: for the lower bound, use the Hasse lower bound on `|a_p|` on a positive-density set of primes. Alternatively, use a Tauberian argument on the Rankin–Selberg Dirichlet series with the TC residue.

**C6. Divisor-moment bound** `Σ_{n≤x} d(n)⁴ ≪ x(1+log x)^{15}`.
- Available: TC `card_divisors_pow_le_zeta_pow` and `sum_Ioc_zeta_pow_le_mul_one_add_log_pow`. Combining them gives the bound.

## D. Deep analytic inputs (literature)

**D1. Assing [As, Prop A.1]**, shifted convolution with general moduli and `θ = 7/64`.
- Missing entirely. It needs spectral theory of `Γ₀(N)` (Kuznetsov, Kim–Sarnak).
- Major project. Used only in Lemma 1 (long blocks).
- Stated in `Solution.lean` as the cited input `assing_shifted` (proof `sorry`), in the case
  `f = g = F`, `M₁ = M₂`, `P₁ = P₂` and `G = W₁ ⊗ W₂`. The derivative constants are a parameter
  `c : ℕ → ℝ`, and the conclusion has `K P^A` for constants `K, A` depending on `ε` and `c`
  ("polynomially in `P`"). Its use: `LB.offline_bound`, with the weight
  `W_U(t) = e^{c₀(U - t)/q} Φ(t/U)(t/U)^{-1/2}` (`LB.Wt`), whose derivatives are bounded by
  `LB.Wt_deriv` with `P = 1 + c₀U/q`.

**D2. Blomer–Michel [BM, Cor 3.1]**, sieve bound for multiplicative functions on lattices.
- Available: TC Selberg sieve basics.
- Missing: the corollary itself (it rests on Prop. 3.1 and the bounds (3.5)–(3.6) for
  `Σ_{p ≤ z} |λ_f(p)|/p`, which need the symmetric-power L-functions).
- Used only for "9/10 admissible".
- Stated in `Solution.lean` as the cited input `blomerMichel_sieve` (proof `sorry`), for
  `f₁ = f₂ = F`. The membership `S ∈ C_q(X, Y)` is written out with the constant `A₀` of `O(Y)`
  explicit, and the Ramanujan bound (3.4) is a hypothesis. Its use: `AD.good_sum`, for
  `S = Λ_η ∩ [U, 2U]²` with `X = U²/q` and `Y = 1 + U q^{-1/400}`; the counting condition is
  `lattice_count` (first assertion) for the sublattices `{x ≡ ηy, d₁ ∣ x, d₂ ∣ y}` of index
  `q d₁ d₂` (`AD.index_latD`).

## E. Elementary results (new formalization, no obstruction expected)

- `height_packing`. Northcott lower bound `c(d) > 0` for positive heights in bounded degree: TC `finite_setOf_absMulHeight₁_le` + Kronecker `absLogHeight₁_eq_zero_iff`. Coset counting via `ZMod m` modules.
- `tame_rank_le_two`, `tail`, `lemma3_span`. Combinatorics plus heights. All three are now proved. For `lemma3_span` the `p`-adic root and the product formula were replaced by integer resultants (ML `Polynomial.resultant`, `exists_mul_add_mul_eq_C_resultant`, `resultant_ne_zero`), Mahler measures (ML `Polynomial.mahlerMeasure`, TC `log_mahlerMeasure_eq_mul_absLogHeight₁`, `primitiveMinpoly_dvd_iff`) and `AdjoinRoot`; see `Blueprint.md` §7.
- `lattice_count`. TC `ZLattice.IsShortestPair`, `exists_abs_ncard_smul_inter_vadd_sub_le`; or a direct slicing argument.
- `spacing`, `delta_reduction_bijective`, `generator_generates_quotient`, `Xchars_facts`, `unitRoot_spec` (ML `hensels_lemma`), `ap_eq_zero_of_dvd` (TC Hasse).

## F. Foundational obstructions encountered in Phase 1

None of the definitions required an unproven well-definedness statement. The choice-based
definitions (`unitRoot`, `ordinaryPAdicL`, `signedPAdicL`) are total: they use `dite` on an
existence proposition, and their canonicity is stated as challenge theorems. `modSymRat` involves
no choice, because `ℚ → ℝ` is injective. `modSym` uses a Bochner integral, and its integrability
is stated (`integrableOn_modSym`).

## G. Phase 2 status of the §2 lemmas

* Proved in `Solution.lean`: `height_packing`, `tame_rank_le_two`, `tail`, `lattice_count`.
* `line_bound` is **blocked by the Ramanujan bound at finitely many primes.** The bound must hold
  uniformly in `a`, so it needs `|λ_f(ℓ^k)| ≤ k + 1` at every prime `ℓ`.
  * At almost all primes this follows from `IsNewformOf` together with the Hasse bound (Tau Ceti).
  * At bad primes it follows from Tau Ceti's bad-prime results.
  * At the finitely many good primes where `IsNewformOf` does not pin `a_ℓ(F)`, it needs either
    Deligne's theorem (Eichler–Shimura plus Weil) or the equality `a_ℓ(F) = a_ℓ(E)` at all good
    primes. That equality is strong multiplicity one between `F` and `E`, which presupposes
    modularity or Chebotarev for the Galois representations. None of these is available.
  * The other ingredient, the mean-square bound `Σ_{n ≤ x} |λ_f(n)|² ≪ x`, is available: it follows
    from Mathlib's `CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le` by partial summation.
* `lattice_count` is proved with constant `C = 400`, by a direct discrete argument; no measure
  theory and no Tau Ceti lattice API is used.
  * Index and determinant: for a primitive `u ∈ Λ`, every `x ∈ Λ` has `D₀ ∣ det(u, x)`, and some
    `w ∈ Λ` has `det(u, w) = D₀` (Mathlib's `AddSubgroup.index_eq_natAbs_det`).
  * A shortest vector `v` (so `l² = |v|²`) and a reduced partner `w` with `2|v·w| ≤ |v|²` give
    `1 ≤ l`, `l² ≤ 2D₀` and `|v₁| + |v₂| + |w₁| + |w₂| ≤ 8D₀/l`.
  * First assertion, small box (`l(U₁ + U₂) < 2D₀`): the box meets at most three lines parallel
    to `v`, and each line in at most `2(U₁ + U₂)/l + 1` points.
  * First assertion, large box: every `z ∈ ℤ²` is uniquely a point of `Λ` plus one of the `D₀`
    integer points `av + bw` with `0 ≤ a, b < 1`. Hence `D₀` times the count lies between the
    numbers of integer points of the box shrunk and enlarged by `2(|v_i| + |w_i|) + 1` in the
    `i`-th coordinate, which gives `U₁U₂/D₀ + O(1 + max(U₁,U₂)/l)`.
  * Second assertion: take `u ∈ Λ \ {0}` minimising `F(u) = max(|u₁|/U₁, |u₂|/U₂)`. The box meets
    at most `4F(u)U₁U₂/D₀ + 1` lines parallel to `u`, each in at most `2/F(u) + 1` points. The two
    hypothesised independent vectors give `F(u) ≤ 2`, `D₀ ≤ 8U₁U₂` and `D₀ ≤ 4F(u)U₁U₂`, so the
    product is at most `32 U₁U₂/D₀`.

**Update (Phase 2).** The Rankin–Selberg lower bound `∑_{n ≤ x}|λ_f(n)|²/n ≫ log x` is now proved
(`rankinSelberg_lower`): Tau Ceti already contains the Rankin–Selberg residue formula
(`TauCeti.NumberTheory.ModularForms.Petersson.RankinSelberg`), so no new analytic theory was needed.

