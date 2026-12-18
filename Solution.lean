/-
Solution file (Phase 2 work in progress; definitions copied verbatim from Challenge.lean) for the manuscript
"Vanishing of cyclotomic analytic μ-invariants at large primes".

Every definition below is complete (no `sorry`, no axioms, no opaque constants).
Only the proofs of the designated challenge theorems are `sorry`.
Manuscript references: §1–§6 are the sections of the manuscript; equation labels
(birch), (gap), (spacing), (fourier), (scale), (tail), (line), (amplify), (afe), (mix),
(individual) are the manuscript's `\label`s; "Lemma 1–4" are `upper`, `lower`, `span`, `up4`.
-/
import TauCeti.AlgebraicGeometry.EllipticCurve.Modularity.Newform
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.NeronLattice
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GoodPrimes
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import TauCeti.NumberTheory.ModularForms.Twist.Basic
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.Analysis.Normed.Field.RootsOfUnity
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.GroupTheory.FiniteAbelian.Duality
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Integral
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.Mertens.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Summable

set_option autoImplicit false

noncomputable section

open UpperHalfPlane HeckeRing.GL2 Complex Polynomial
open scoped Classical

namespace MuZero

/-! ## §1. Setup: the curve, its period, its newform, its modular symbols -/

/-- §1. `NeZero (p ^ j)` for a prime `p` (bookkeeping instance so that `ZMod (p ^ j)` is finite). -/
instance instNeZeroPow (p j : ℕ) [Fact p.Prime] : NeZero (p ^ j) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- §1. `Ω`: the least positive real period of a Néron differential of `E`, i.e. the least
positive real element of the period lattice of a global minimal equation (Tau Ceti's
`WeierstrassCurve.neronLattice`). -/
def period (E : WeierstrassCurve ℚ) [E.IsElliptic] : ℝ :=
  E.neronLattice.leastPositiveRealPeriod

/-- §1. `a_p = p + 1 - #Ẽ(𝔽_p)`, with `Ẽ` the reduction of a minimal model of `E` over `ℤ_p`.
(Tau Ceti: `frobeniusTrace_def : W.frobeniusTrace = #𝔽 + 1 - W.pointCount`.) -/
def ap (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : ℤ :=
  (((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).frobeniusTrace

/-- §1. "`p` is a good prime of `E`" (Tau Ceti's `WeierstrassCurve.HasGoodReductionAt`). -/
def IsGoodPrime (E : WeierstrassCurve ℚ) (p : ℕ) [hp : Fact p.Prime] : Prop :=
  E.HasGoodReductionAt ⟨p, hp.out⟩

/-- §1. The Fourier coefficient `a_n` of the newform `f = ∑ a_n e(nz)`. -/
def coeffF {M : ℕ} [NeZero M] (F : Newform M 2) (n : ℕ) : ℂ :=
  (qExpansion 1 F.toCuspForm).coeff n

/-- §1. The modular symbol `[x] = Ω⁻¹ Re ∫_{i∞}^{x} 2πi f(z) dz`, computed along the vertical
path `z = x + it`, `t ∈ (0,∞)`; there `∫_{i∞}^{x} 2πi f(z) dz = 2π ∫_0^∞ f(x+it) dt`. -/
def modSym (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (x : ℚ) : ℝ :=
  (2 * Real.pi * ∫ t in Set.Ioi (0 : ℝ),
      (F.toCuspForm : ℍ → ℂ) (ofComplex ((x : ℂ) + (t : ℂ) * I))).re / period E

/-- §1. The rational number equal to `[x]` (the value is rational by `exists_denominator`);
`0` if `[x]` were irrational. There is no choice involved: `ℚ → ℝ` is injective. -/
def modSymRat (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (x : ℚ) : ℚ :=
  if h : ∃ r : ℚ, (r : ℝ) = modSym E F x then h.choose else 0

/-! ## §1. The groups `G`, `Δ`, the characters `𝒳`, the sums `S(a)` -/

/-- §1. `Δ = {η ∈ G : η^{p-1} = 1}` inside `G = (ℤ/p^jℤ)ˣ`. -/
def Delta (p j : ℕ) : Subgroup (ZMod (p ^ j))ˣ :=
  (powMonoidHom (p - 1) : (ZMod (p ^ j))ˣ →* (ZMod (p ^ j))ˣ).ker

-- The extra imports of this file make `IsDomain.of_isSimpleRing` available, which changes the
-- instance found inside the definition below; erasing it here makes the elaborated term the same
-- as in `Challenge.lean`.
attribute [-instance] IsDomain.of_isSimpleRing in
/-- §1. `𝒳`: the primitive Dirichlet characters modulo `q = p^j` trivial on `Δ`. -/
def Xchars (p j : ℕ) [Fact p.Prime] : Finset (DirichletCharacter ℂ (p ^ j)) :=
  (Set.toFinite {χ : DirichletCharacter ℂ (p ^ j) |
    χ.IsPrimitive ∧ ∀ η ∈ Delta p j, χ (η : ZMod (p ^ j)) = 1}).toFinset

/-- §1. `S(a) = ∑_{η ∈ Δ} [ηa/q]`. -/
def S (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (p j : ℕ) [Fact p.Prime] (a : (ZMod (p ^ j))ˣ) : ℝ :=
  ∑ η ∈ (Delta p j : Set (ZMod (p ^ j))ˣ).toFinset,
    modSym E F ((((η * a : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)).val : ℚ) / (p ^ j : ℚ))

/-- §1. `S(a)` computed from a `ℚ`-valued symbol `sym` (used on the `p`-adic side). -/
def Ssym (sym : ℚ → ℚ) (p j : ℕ) [Fact p.Prime] (a : (ZMod (p ^ j))ˣ) : ℚ :=
  ∑ η ∈ (Delta p j : Set (ZMod (p ^ j))ˣ).toFinset,
    sym ((((η * a : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)).val : ℚ) / (p ^ j : ℚ))

/-- §1. `τ(χ) = ∑_{a ∈ G} χ(a) e_q(a)`, `e_q(x) = e(x/q)` (Mathlib's `gaussSum` with
`ZMod.stdAddChar`). -/
def tau {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  gaussSum χ ZMod.stdAddChar

/-- §1. `L(E, χ, 1)`: the central value of the twist of `f` with coefficients `a_n χ(n)`.
It is the value at `s = 1` of the entire `L`-function (Mathlib's `ModularForm.L`, defined by
the Mellin transform) of the twisted cusp form (Tau Ceti's `CuspForm.twist`, of level `M q²`,
whose `n`-th coefficient is `χ(n) a_n` by `CuspForm.qExpansion_twist_coeff`). -/
def twistedL {M : ℕ} [NeZero M] (F : Newform M 2) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ModularForm.L (k := 2) (by norm_num)
    (CuspForm.twist (L := M * q * q) (fun x : ZMod q => χ x) (Dvd.intro q rfl)
      (Dvd.intro_left M (by ring)) F.toCuspForm) 1

/-- §1. `M(q) = 𝔼_{χ ∈ 𝒳} |L(E,χ,1)|²` for `q = p^j`. -/
def secondMoment {M : ℕ} [NeZero M] (F : Newform M 2) (p j : ℕ) [Fact p.Prime] : ℝ :=
  (∑ χ ∈ Xchars p j, ‖twistedL F χ‖ ^ 2) / (Xchars p j).card

/-- §1. Uniform average `𝔼_a` over `G = (ℤ/p^jℤ)ˣ`. -/
def avgG (p j : ℕ) [Fact p.Prime] (g : (ZMod (p ^ j))ˣ → ℝ) : ℝ :=
  (∑ a, g a) / Fintype.card (ZMod (p ^ j))ˣ

/-- §1. The reduction map `(ℤ/p^jℤ)ˣ → (ℤ/p^{j-1}ℤ)ˣ` (fibers "modulo `q/p`"). -/
def redUnits (p j : ℕ) : (ZMod (p ^ j))ˣ →* (ZMod (p ^ (j - 1)))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p (Nat.sub_le j 1))

/-- §1. `S°`: `S` minus its average over each fiber of reduction modulo `q/p`. -/
def Scirc (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (p j : ℕ) [Fact p.Prime] (a : (ZMod (p ^ j))ˣ) : ℝ :=
  S E F p j a -
    (∑ b ∈ Finset.univ.filter (fun b => redUnits p j b = redUnits p j a), S E F p j b) /
      (Finset.univ.filter (fun b => redUnits p j b = redUnits p j a)).card

/-- §1, (gap): `p ∣ D (S(a) - S(a'))` whenever `a ≡ a' (mod q/p)`. -/
def GapProperty (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (D : ℕ) (p j : ℕ) [Fact p.Prime] : Prop :=
  ∀ a a' : (ZMod (p ^ j))ˣ, redUnits p j a = redUnits p j a' →
    ∃ n : ℤ, (D : ℝ) * (S E F p j a - S E F p j a') = p * n

/-! ## §1. The cyclotomic `p`-adic `L`-functions -/

/-- §1. `γ` is a topological generator of `1 + pℤ_p` (Tau Ceti's `unitsPrincipal p 1`). -/
def IsTopGenerator (p : ℕ) [Fact p.Prime] (γ : ℤ_[p]ˣ) : Prop :=
  ∃ h : γ ∈ TauCeti.unitsPrincipal p 1,
    (Subgroup.closure ({⟨γ, h⟩} : Set (TauCeti.unitsPrincipal p 1))).topologicalClosure = ⊤

/-- §1. The polynomial `∑_{k < p^{j-1}} S(γ^k) X^k` ("coefficients `S(a)` in generator order"). -/
def genPoly (sym : ℚ → ℚ) (p : ℕ) [Fact p.Prime] (γ : ℤ_[p]ˣ) (j : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (p ^ (j - 1)),
    monomial k (Ssym sym p j (Units.map (PadicInt.toZModPow j).toMonoidHom γ ^ k))

/-- §1. Evaluation of `L ∈ ℤ_p⟦T⟧` at a point `z ∈ ℂ_p` (used at `z = ζ - 1`, `‖z‖ < 1`). -/
def evalDisc (p : ℕ) [Fact p.Prime] (L : PowerSeries ℤ_[p]) (z : ℂ_[p]) : ℂ_[p] :=
  ∑' n, algebraMap ℚ_[p] ℂ_[p] ((PowerSeries.coeff n L : ℤ_[p]) : ℚ_[p]) * z ^ n

/-- §1. The unit root `α ∈ ℤ_p` of `X² - aX + p` (unique; exists when `p ∤ a`, see
`unitRoot_spec`). -/
def unitRoot (p : ℕ) [Fact p.Prime] (a : ℤ) : ℤ_[p] :=
  if h : ∃ α : ℤ_[p], IsUnit α ∧ α ^ 2 - a * α + p = 0 then h.choose else 0

/-- §1. Interpolation property of the ordinary (Mazur–Tate–Teitelbaum) series on the trivial
tame component, with generator `γ ↦ 1 + T`: for `j ≥ 2` and every primitive `p^{j-1}`-th root of
unity `ζ`, `∑_{aΔ} S(a) χ(a) = α^j · L(ζ - 1)` where `χ(γ) = ζ`. -/
def IsOrdinaryInterpolant (sym : ℚ → ℚ) (p : ℕ) [Fact p.Prime] (a : ℤ) (γ : ℤ_[p]ˣ)
    (L : PowerSeries ℤ_[p]) : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ (j - 1)) →
    aeval ζ (genPoly sym p γ j) =
      (algebraMap ℚ_[p] ℂ_[p] ((unitRoot p a : ℤ_[p]) : ℚ_[p])) ^ j * evalDisc p L (ζ - 1)

/-- §1. Interpolation property of Pollack's signed series (`e = 0`: plus, even `j`;
`e = 1`: minus, odd `j`): `∑_{aΔ} S(a) χ(a) = (-1)^{⌈j/2⌉} ∏_{1 ≤ i < j-1, i ≡ j (2)} Φ_{p^i}(ζ) ·
L^±(ζ - 1)`. The sign is the one forced by Pollack's normalisation
`L_p(α) = L^+ log^+ + α L^- log^-`, `log^± = p⁻¹ ∏ Φ_{p^{2n}/p^{2n-1}}(1+T)/p` (see
Correspondence.md; the manuscript says "up to sign"). -/
def IsSignedInterpolant (sym : ℚ → ℚ) (p : ℕ) [Fact p.Prime] (e : ℕ) (γ : ℤ_[p]ˣ)
    (L : PowerSeries ℤ_[p]) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j % 2 = e → ∀ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ (j - 1)) →
    aeval ζ (genPoly sym p γ j) =
      (-1 : ℂ_[p]) ^ ((j + 1) / 2) *
        (∏ i ∈ (Finset.Ico 1 (j - 1)).filter (fun i => i % 2 = j % 2),
          aeval ζ (cyclotomic (p ^ i) ℚ)) * evalDisc p L (ζ - 1)

/-- §1. `L_p(E) ∈ ℤ_p⟦T⟧`: the series with the ordinary interpolation property (unique by
`ordinaryInterpolant_unique`, exists for large ordinary `p` by `exists_ordinaryInterpolant`);
`0` if none exists. -/
def ordinaryPAdicL (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (p : ℕ) [Fact p.Prime] (γ : ℤ_[p]ˣ) : PowerSeries ℤ_[p] :=
  if h : ∃ L, IsOrdinaryInterpolant (modSymRat E F) p (ap E p) γ L then h.choose else 0

/-- §1. `L_p^+(E)` (`e = 0`) and `L_p^-(E)` (`e = 1`), Pollack's signed series. -/
def signedPAdicL (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (p : ℕ) [Fact p.Prime] (e : ℕ) (γ : ℤ_[p]ˣ) : PowerSeries ℤ_[p] :=
  if h : ∃ L, IsSignedInterpolant (modSymRat E F) p e γ L then h.choose else 0

/-- §1. "The `μ`-invariant vanishes": some coefficient is a `p`-adic unit. -/
def MuVanishes (p : ℕ) [Fact p.Prime] (L : PowerSeries ℤ_[p]) : Prop :=
  ∃ n, IsUnit (PowerSeries.coeff n L)

/-! ## §1. Main theorem -/

-- The proof of `main_theorem` (the descent of the final section of the manuscript) uses the
-- lemmas of §3–§5, so in this file it is placed at the end, after them.

/-! ## §1. Claims supporting the setup -/

/-- §1 (well-definedness of `[x]`): the integrand is integrable on `(0, ∞)`. -/
theorem integrableOn_modSym (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (x : ℚ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => (F.toCuspForm : ℍ → ℂ) (ofComplex ((x : ℂ) + (t : ℂ) * I)))
      (Set.Ioi 0) := by
  let g : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.upperRightHom x
  have hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = !![1, x; 0, 1] := by
    simp [g, Matrix.GeneralLinearGroup.upperRightHom_apply]
  have hdet : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det := by rw [hg]; simp
  have hmap : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g =
      Matrix.GeneralLinearGroup.upperRightHom (x : ℝ) := by
    ext i j
    simp only [Matrix.GeneralLinearGroup.map_apply, hg, Matrix.GeneralLinearGroup.upperRightHom_apply]
    fin_cases i <;> fin_cases j <;> simp
  let P : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0 :=
    ⟨1, MvPolynomial.isHomogeneous_one _ _⟩
  have h := TauCeti.ModularSymbols.integrableOn_resToImagAxis_periodIntegrand_slash
    (R := ℂ) (w := 0) F.toCuspForm (by norm_num) P hdet
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  rw [resToImagAxis_of_pos _ ht, ModularForm.rat_slash, hmap, TauCeti.ModularForm.slash_upperRightHom_apply]
  simp only [TauCeti.ModularSymbols.periodIntegrand, P, map_one, mul_one]
  congr 1
  ext
  rw [ofComplex_apply_of_im_pos (by simpa using ht)]
  simp [coe_vadd, add_comm, mul_comm]

/-- §1: "Fix a positive integer `D` with `D[x] ∈ ℤ` for every `x`." -/
theorem exists_denominator (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) :
    ∃ D : ℕ, 0 < D ∧ ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n := by
  sorry

/-- §1: `[x]` is rational, so `modSymRat` recovers it. -/
theorem modSymRat_cast (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (x : ℚ) :
    ((modSymRat E F x : ℚ) : ℝ) = modSym E F x := by
  obtain ⟨D, hD, hint⟩ := exists_denominator E F hF
  obtain ⟨n, hn⟩ := hint x
  have h : ∃ r : ℚ, (r : ℝ) = modSym E F x := by
    refine ⟨(n : ℚ) / D, ?_⟩
    have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    push_cast
    rw [← hn]; field_simp
  rw [modSymRat, dif_pos h]
  exact h.choose_spec

/-- §1 (Hasse): for a good prime `p ≥ 5`, `p ∣ a_p` forces `a_p = 0`. -/
theorem ap_eq_zero_of_dvd (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hgood : IsGoodPrime E p) (hdvd : (p : ℤ) ∣ ap E p) : ap E p = 0 := by
  have hcard : Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
    rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]
  have h := WeierstrassCurve.abs_frobeniusTrace_le_two_mul_sqrt_card
    (((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p])
  rw [hcard] at h
  change |((ap E p : ℤ) : ℝ)| ≤ _ at h
  obtain ⟨k, hk⟩ := hdvd
  by_contra hne
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hne hk
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : (p : ℝ) ≤ |((ap E p : ℤ) : ℝ)| := by
    rw [hk]; push_cast; rw [abs_mul, abs_of_pos hp0]
    have : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    nlinarith
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hs : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  nlinarith

section ApSec
open IsDedekindDomain NumberField WeierstrassCurve

namespace ApAux

/-- the frobenius trace is invariant under transport along a field isomorphism -/
lemma frobeniusTrace_map_equiv {F F' : Type*} [Field F] [Field F'] [Finite F] [Finite F']
    (e : F ≃+* F') (W : WeierstrassCurve F) :
    (W.map (e : F →+* F')).frobeniusTrace = W.frobeniusTrace := by
  rw [frobeniusTrace_def, frobeniusTrace_def, pointCount_def, pointCount_def,
    Nat.card_congr e.toEquiv.symm]
  congr 3
  refine Nat.card_congr ?_
  have key : ∀ x y : F, ((W.map (e : F →+* F')).toAffine).Equation (e x) (e y) ↔
      W.toAffine.Equation x y := fun x y =>
    Affine.map_equation W.toAffine (f := (e : F →+* F')) e.injective x y
  exact
    { toFun := fun z => ⟨(e.symm z.1.1, e.symm z.1.2), by
        have h := z.2
        rw [← e.apply_symm_apply z.1.1, ← e.apply_symm_apply z.1.2, key] at h
        exact h⟩
      invFun := fun z => ⟨(e z.1.1, e z.1.2), (key _ _).mpr z.2⟩
      left_inv := fun z => by ext <;> simp
      right_inv := fun z => by ext <;> simp }


/-- the place of `ℚ` at `p` -/
noncomputable abbrev vp (p : ℕ) [hp : Fact p.Prime] : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩

lemma trace_transport (p : ℕ) [hp : Fact p.Prime] (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hgood : ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]) :
    (((E.baseChange ((vp p).adicCompletion ℚ)).minimal ((vp p).adicCompletionIntegers ℚ)).reduction
      ((vp p).adicCompletionIntegers ℚ)).frobeniusTrace = ap E p := by
  set K := (vp p).adicCompletion ℚ
  set R := (vp p).adicCompletionIntegers ℚ
  let φ := Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, hp.out⟩
  let ψ := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨p, hp.out⟩
  letI : Algebra ℚ_[p] K := (φ : ℚ_[p] →+* K).toAlgebra
  letI : Algebra ℤ_[p] R := (ψ : ℤ_[p] →+* R).toAlgebra
  haveI : IsScalarTower ℚ ℚ_[p] K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [show (algebraMap ℚ K) x = ((algebraMap ℚ_[p] K).comp (algebraMap ℚ ℚ_[p])) x from by
      congr 1; exact Subsingleton.elim _ _]
    rfl
  have hRS : (algebraMap R K).comp (algebraMap ℤ_[p] R) =
      (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p]) := by
    refine RingHom.ext fun x => ?_
    exact PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) ⟨p, hp.out⟩ x
  haveI : IsLocalHom (algebraMap ℤ_[p] R) :=
    ⟨fun a ha => by
      have := ha.map (ψ.symm : R →+* ℤ_[p])
      simpa [RingHom.algebraMap_toAlgebra] using this⟩
  set W₀ := (E.baseChange ℚ_[p]).minimal ℤ_[p]
  have h1 : (W₀.baseChange K).HasGoodReduction R := HasGoodReduction.baseChange ℤ_[p] R hRS hgood
  haveI : IsMinimal R (W₀.baseChange K) := h1.toIsMinimal
  haveI : IsMinimal ℤ_[p] W₀ := hgood.toIsMinimal
  have h2 := reduction_baseChange ℤ_[p] R hRS W₀
  obtain ⟨C, hC⟩ := (E.baseChange ℚ_[p]).exists_smul_eq_minimal ℤ_[p]
  obtain ⟨C₂, hC₂⟩ := (E.baseChange K).exists_smul_eq_minimal R
  have hW : W₀.baseChange K = (C.baseChange K) • E.baseChange K := by
    show ((E.baseChange ℚ_[p]).minimal ℤ_[p]).baseChange K = _
    rw [← hC, ← baseChange_smul_baseChange, baseChange_baseChange]
  have hD : (C₂ * (C.baseChange K)⁻¹) • W₀.baseChange K = (E.baseChange K).minimal R := by
    rw [hW, mul_smul, inv_smul_smul, hC₂]
  haveI : (W₀.baseChange K).IsElliptic := by rw [hW]; infer_instance
  obtain ⟨D', hD'⟩ := exists_smul_reduction_eq_of_isMinimal_smul R _ hD
  have hv : ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) (D : VariableChange F),
      (D • W).frobeniusTrace = W.frobeniusTrace := by
    intro F _ _ W D
    rw [frobeniusTrace_def, frobeniusTrace_def, variableChange_pointCount]
  rw [← hD', hv, h2]
  unfold ap
  let ψr : ℤ_[p] ≃+* R := ψ.toAlgEquiv.toRingEquiv
  let e := IsLocalRing.ResidueField.mapEquiv ψr
  have he : (e : IsLocalRing.ResidueField ℤ_[p] →+* IsLocalRing.ResidueField R) =
      algebraMap (IsLocalRing.ResidueField ℤ_[p]) (IsLocalRing.ResidueField R) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x => ?_)
    rfl
  rw [baseChange, ← he]
  exact frobeniusTrace_map_equiv e _


/-- the residue field of the completion of `ℚ` at `w` has `ℓ_w` elements -/
lemma card_res (w : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) w : Nat.Primes) : ℕ) := by
  rw [w.natCard_residueField_adicCompletionIntegers_eq_absNorm, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]
  set e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have h1 := Nat.card_congr (Ideal.quotientEquiv w.asIdeal (w.asIdeal.map (e : 𝓞 ℚ →+* ℤ)) e rfl).toEquiv
  rw [h1, ← Rat.HeightOneSpectrum.span_natGenerator,
    Nat.card_congr (Int.quotientSpanNatEquivZMod _).toEquiv, Nat.card_zmod]
  rfl

/-- the first coefficient of the local power series is the Frobenius trace -/
lemma coeff_one_localPowerSeries (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.coeff 1 (W.localPowerSeries R) = ((W.minimal R).reduction R).frobeniusTrace := by
  set a := ((W.minimal R).reduction R).frobeniusTrace
  have hP : (W.localPolynomial R).coeff 0 = 1 ∧ (W.localPolynomial R).coeff 1 = -a := by
    have g1 : ∀ b c : ℤ, ((1 : Polynomial ℤ) - Polynomial.C b * Polynomial.X +
        Polynomial.C c * Polynomial.X ^ 2).coeff 0 = 1 ∧ ((1 : Polynomial ℤ) - Polynomial.C b *
        Polynomial.X + Polynomial.C c * Polynomial.X ^ 2).coeff 1 = -b := by
      intro b c; constructor <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
    have g2 : ∀ b : ℤ, ((1 : Polynomial ℤ) - Polynomial.C b * Polynomial.X).coeff 0 = 1 ∧
        ((1 : Polynomial ℤ) - Polynomial.C b * Polynomial.X).coeff 1 = -b := by
      intro b; constructor <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
    by_cases h : (W.minimal R).HasGoodReduction R
    · rw [localPolynomial_eq_of_hasGoodReduction R W h]; exact g1 _ _
    · rw [localPolynomial_eq_of_not_hasGoodReduction R W h]; exact g2 _
  set P : PowerSeries ℤ := (W.localPolynomial R : PowerSeries ℤ)
  have hP0 : PowerSeries.constantCoeff P = ((1 : ℤˣ) : ℤ) := by
    simp only [P, Polynomial.constantCoeff_coe, Units.val_one]
    exact hP.1
  have hmul := PowerSeries.mul_invOfUnit P 1 hP0
  have h1 := congrArg (PowerSeries.coeff 1) hmul
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton] at h1
  have hc0 : PowerSeries.coeff 0 (P.invOfUnit 1) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]; simp
  unfold localPowerSeries
  simp only [P, Polynomial.coeff_coe, PowerSeries.coeff_one] at h1 hc0 ⊢
  rw [hP.1, hP.2, hc0] at h1
  simp at h1
  linarith


/-- the coefficient of the `L`-function at a prime -/
lemma LFunction_prime (E : WeierstrassCurve ℚ) (p : ℕ) [hp : Fact p.Prime] :
    E.LFunction p = PowerSeries.coeff 1 ((E.baseChange ((vp p).adicCompletion ℚ)).localPowerSeries
      ((vp p).adicCompletionIntegers ℚ)) := by
  set q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun w =>
    Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))
  set g : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun w =>
    (E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ)
  have hcard : ∀ w : HeightOneSpectrum (𝓞 ℚ), q w = Ideal.absNorm w.asIdeal := fun w =>
    w.natCard_residueField_adicCompletionIntegers_eq_absNorm
  haveI : Northcott q := by
    have e : q = fun w : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm w.asIdeal := funext hcard
    rw [e]; infer_instance
  have hLF : E.LFunction = ArithmeticFunction.eulerProduct
      (fun w => ArithmeticFunction.ofPowerSeries (q w) (g w)) := by
    rw [WeierstrassCurve.LFunction]
    congr 1
    funext w
    rw [show ArithmeticFunction.ofPowerSeries (q w) (g w) =
      (E.baseChange (w.adicCompletion ℚ)).localEulerFactor (w.adicCompletionIntegers ℚ) from rfl]
    congr 1
    unfold baseChange
    congr 1
    exact Subsingleton.elim _ _
  have hg1 : ∀ w, PowerSeries.constantCoeff (g w) = 1 := fun w =>
    constantCoeff_localPowerSeries _ _
  obtain ⟨s, hs, hvs⟩ := ((ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg1 p).and
    (Filter.eventually_ge_atTop ({vp p} : Finset (HeightOneSpectrum (𝓞 ℚ))))).exists
  rw [hLF, ← hs]
  have hv : vp p ∈ s := hvs (Finset.mem_singleton_self _)
  have hq : ∀ w, q w = ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) w : Nat.Primes) : ℕ) :=
    fun w => card_res w
  have hfp : ∀ w, ArithmeticFunction.ofPowerSeries (q w) (g w) p =
      if w = vp p then PowerSeries.coeff 1 (g w) else 0 := by
    intro w
    have hℓ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) w).2
    have hq1 : 1 < q w := by rw [hq]; exact hℓ.one_lt
    rw [ArithmeticFunction.ofPowerSeries_apply hq1]
    split_ifs with hw
    · have : q w = p := by
        rw [hq, hw]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [show p = q w ^ 1 by rw [this, pow_one]]
      exact (Nat.pow_right_injective hq1).extend_apply _ _ 1
    · refine Function.extend_apply' _ _ _ ?_
      rintro ⟨k, hk⟩
      apply hw
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp only [pow_zero] at hk
        exact hp.out.one_lt.ne' hk.symm
      have hdvd : q w ∣ p := hk ▸ dvd_pow_self _ hk0
      have hℓ' : (q w).Prime := by rw [hq]; exact hℓ
      have heq : q w = p := (Nat.prime_dvd_prime_iff_eq hℓ' hp.out).mp hdvd
      have h2 : Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) w = ⟨p, hp.out⟩ :=
        Subtype.ext (by rw [← hq]; exact heq)
      rw [vp, ← h2, Equiv.symm_apply_apply]
  have hf1 : ∀ w, ArithmeticFunction.ofPowerSeries (q w) (g w) 1 = 1 := fun w => by
    rw [ArithmeticFunction.ofPowerSeries_apply_one, hg1]
  have key : ∀ t : Finset (HeightOneSpectrum (𝓞 ℚ)),
      (∏ w ∈ t, ArithmeticFunction.ofPowerSeries (q w) (g w)) 1 = 1 ∧
      (∏ w ∈ t, ArithmeticFunction.ofPowerSeries (q w) (g w)) p =
        if vp p ∈ t then PowerSeries.coeff 1 (g (vp p)) else 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, ArithmeticFunction.one_one, true_and, Finset.notMem_empty,
        if_false]
      exact ArithmeticFunction.one_apply_ne hp.out.one_lt.ne'
    | insert w t hwt ih =>
      rw [Finset.prod_insert hwt]
      refine ⟨by rw [ArithmeticFunction.mul_apply_one, hf1, ih.1, one_mul], ?_⟩
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (fun a b => ArithmeticFunction.ofPowerSeries (q w) (g w) a *
          (∏ w ∈ t, ArithmeticFunction.ofPowerSeries (q w) (g w)) b),
        Nat.Prime.sum_divisors hp.out, Nat.div_self hp.out.pos, Nat.div_one, hfp, hf1, ih.1, ih.2]
      by_cases hw : w = vp p
      · subst hw
        rw [if_neg hwt, if_pos rfl, if_pos (Finset.mem_insert_self _ _)]; ring
      · rw [if_neg hw, zero_mul, zero_add, one_mul]
        by_cases hvt : vp p ∈ t
        · rw [if_pos hvt, if_pos (Finset.mem_insert_of_mem hvt)]
        · rw [if_neg hvt, if_neg (fun h => by
            rcases Finset.mem_insert.mp h with h | h
            · exact hw h.symm
            · exact hvt h)]
  rw [(key s).2, if_pos hv]

end ApAux

end ApSec

/-- §1: compatibility of `a_p` with Mathlib's `L`-function coefficients at good primes. -/
theorem ap_eq_LFunction (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hgood : IsGoodPrime E p) : ap E p = E.LFunction p := by
  rw [ApAux.LFunction_prime, ApAux.coeff_one_localPowerSeries, ApAux.trace_transport p E hgood]

/-- §1: existence and uniqueness of the unit root of `X² - aX + p` when `p ∤ a`. -/
theorem unitRoot_spec (p : ℕ) [Fact p.Prime] (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    IsUnit (unitRoot p a) ∧ unitRoot p a ^ 2 - a * unitRoot p a + p = 0 ∧
      ∀ β : ℤ_[p], IsUnit β → β ^ 2 - a * β + p = 0 → β = unitRoot p a := by
  have hna : ‖(a : ℤ_[p])‖ = 1 := by
    rw [← PadicInt.isUnit_iff, ← not_not (a := IsUnit _), PadicInt.not_isUnit_iff,
      PadicInt.norm_int_lt_one_iff_dvd]
    exact ha
  have hex : ∃ α : ℤ_[p], IsUnit α ∧ α ^ 2 - a * α + p = 0 := by
    let F : ℤ[X] := X ^ 2 - C a * X + C (p : ℤ)
    have hF : ∀ z : ℤ_[p], F.aeval z = z ^ 2 - a * z + p := by
      intro z; simp [F]
    have hF' : ∀ z : ℤ_[p], F.derivative.aeval z = 2 * z - a := by
      intro z; simp [F]; left; exact map_ofNat (aeval z) 2
    have hd : ‖F.derivative.aeval (a : ℤ_[p])‖ = 1 := by
      rw [hF']; ring_nf; simpa using hna
    have hnorm : ‖F.aeval (a : ℤ_[p])‖ < ‖F.derivative.aeval (a : ℤ_[p])‖ ^ 2 := by
      rw [hd, hF]; ring_nf
      simpa using PadicInt.norm_p_lt_one (p := p)
    obtain ⟨z, hz, hza, -, -⟩ := hensels_lemma hnorm
    refine ⟨z, ?_, by rwa [hF] at hz⟩
    rw [hd] at hza
    by_contra hzu
    rw [PadicInt.not_isUnit_iff] at hzu
    have : ‖(a : ℤ_[p])‖ < 1 := by
      have h := PadicInt.nonarchimedean z (-(z - a))
      rw [norm_neg] at h
      have : z + -(z - a) = a := by ring
      rw [this] at h
      exact lt_of_le_of_lt h (max_lt hzu hza)
    linarith
  have hspec := hex.choose_spec
  have hdef : unitRoot p a = hex.choose := by simp [unitRoot, hex]
  refine ⟨hdef ▸ hspec.1, hdef ▸ hspec.2, ?_⟩
  intro β hβ hβeq
  rw [hdef]
  set α := hex.choose
  by_contra hne
  have h1 : (β - α) * (β + α - a) = 0 := by linear_combination hβeq - hspec.2
  have h2 : β + α - a = 0 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
  have h3 : β * α = p := by linear_combination (-1 : ℤ_[p]) * hβeq + β * h2
  have : IsUnit (p : ℤ_[p]) := h3 ▸ hβ.mul hspec.1
  rw [PadicInt.isUnit_iff] at this
  have := PadicInt.norm_p_lt_one (p := p)
  linarith

namespace EvalAux
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

/-- the embedding `ℤ_p → ℂ_p` -/
noncomputable def ι : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

lemma ι_apply (x : ℤ_[p]) : ι x = algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) := rfl

lemma norm_ι (x : ℤ_[p]) : ‖(ι x : ℂ_[p])‖ = ‖x‖ := by
  rw [ι_apply, norm_algebraMap', PadicInt.norm_def]

lemma ι_injective : Function.Injective (ι (p := p)) := by
  intro x y h
  have := norm_ι (x - y)
  rw [map_sub, h, sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)

lemma evalDisc_eq (L : PowerSeries ℤ_[p]) (z : ℂ_[p]) :
    evalDisc p L z = ∑' n, ι (coeff n L) * z ^ n := rfl

lemma summable_norm (L : PowerSeries ℤ_[p]) {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    Summable fun n => ‖ι (coeff n L) * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, norm_pow, norm_ι]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

lemma evalDisc_sub (L L' : PowerSeries ℤ_[p]) {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    evalDisc p (L - L') z = evalDisc p L z - evalDisc p L' z := by
  simp only [evalDisc_eq, map_sub, sub_mul]
  exact ((summable_norm L hz).of_norm).tsum_sub (summable_norm L' hz).of_norm

lemma evalDisc_mul (L L' : PowerSeries ℤ_[p]) {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    evalDisc p (L * L') z = evalDisc p L z * evalDisc p L' z := by
  simp only [evalDisc_eq]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm L hz)
    (summable_norm L' hz)]
  congr 1; ext n
  rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  rw [map_mul, ← hkl, pow_add]; ring

lemma evalDisc_C (a : ℤ_[p]) (z : ℂ_[p]) : evalDisc p (PowerSeries.C a) z = ι a := by
  rw [evalDisc_eq, tsum_eq_single 0]
  · simp
  · intro n hn; simp [PowerSeries.coeff_C, hn]

lemma evalDisc_one (z : ℂ_[p]) : evalDisc p 1 z = 1 := by
  simpa using evalDisc_C (p := p) 1 z

lemma evalDisc_poly (P : Polynomial ℤ_[p]) (z : ℂ_[p]) :
    evalDisc p (P : PowerSeries ℤ_[p]) z = (P.map ι).eval z := by
  rw [evalDisc_eq, tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  · rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)]
    · simp
    · exact lt_of_le_of_lt (Polynomial.natDegree_map_le) (Nat.lt_succ_self _)
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hn)]

lemma evalDisc_ne_zero_of_isUnit (u : (PowerSeries ℤ_[p])ˣ) {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    evalDisc p (u : PowerSeries ℤ_[p]) z ≠ 0 := by
  intro h
  have := evalDisc_mul (u : PowerSeries ℤ_[p]) (↑u⁻¹) hz
  rw [Units.mul_inv, evalDisc_one, h, zero_mul] at this
  exact one_ne_zero this

/-- A nonzero series has finitely many zeros in the open unit disc. -/
lemma finite_zeros (L : PowerSeries ℤ_[p]) (hL : L ≠ 0) :
    {z : ℂ_[p] | ‖z‖ < 1 ∧ evalDisc p L z = 0}.Finite := by
  obtain ⟨m, P, u, -, -, hP, rfl⟩ :=
    exists_pow_mul_distinguished_mul_unit (PadicInt.irreducible_p (p := p)) hL
  have hPm : (P.map ι).Monic := hP.monic.map _
  refine (Polynomial.finite_setOfPred_isRoot hPm.ne_zero).subset fun z ⟨hz, h0⟩ => ?_
  rw [evalDisc_mul _ _ hz, evalDisc_mul _ _ hz, evalDisc_C, evalDisc_poly] at h0
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
  rcases mul_eq_zero.mp h0 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exfalso
      rw [map_pow] at h
      exact pow_ne_zero _ ((map_ne_zero_iff _ ι_injective).mpr
        (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) h
    · exact absurd h (evalDisc_ne_zero_of_isUnit u hz)
  · exact h

lemma norm_p_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  have : (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (p : ℚ_[p]) := by simp
  rw [this, norm_algebraMap']
  exact Padic.norm_p_lt_one (p := p)

lemma norm_sub_one_lt {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    ‖ζ - 1‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := hζ.norm_sub_one_pow_totient
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Polynomial.eval_one_cyclotomic_prime_pow] at h
  have ht : (p ^ (k + 1)).totient ≠ 0 := (Nat.totient_pos.mpr (pow_pos hp.pos _)).ne'
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) ht).mp (h ▸ norm_p_lt_one)

lemma eq_of_eval_eq (L L' : PowerSeries ℤ_[p]) (S : Set ℕ) (hS : S.Infinite)
    (hS2 : ∀ j ∈ S, 2 ≤ j)
    (h : ∀ j ∈ S, ∀ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ (j - 1)) →
      evalDisc p L (ζ - 1) = evalDisc p L' (ζ - 1)) : L = L' := by
  by_contra hne
  have hp := (Fact.out : p.Prime)
  have hfin := finite_zeros (L - L') (sub_ne_zero.mpr hne)
  have hroot : ∀ j : ℕ, ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ (j - 1)) := fun j => by
    have : NeZero (p ^ (j - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _
  choose ζ hζ using hroot
  refine hS (Set.Finite.of_finite_image (f := fun j => ζ j - 1) (hfin.subset ?_) ?_)
  · rintro _ ⟨j, hj, rfl⟩
    have hz := norm_sub_one_lt (by have := hS2 j hj; omega) (hζ j)
    exact ⟨hz, by rw [evalDisc_sub _ _ hz, h j hj _ (hζ j), sub_self]⟩
  · intro j hj k hk hjk
    have e : ζ j = ζ k := by simpa using hjk
    have := (hζ j).unique (e ▸ hζ k)
    have := Nat.pow_right_injective hp.two_le this.symm
    have := hS2 j hj; have := hS2 k hk; omega

end EvalAux


/-- §1: uniqueness of the ordinary series (so `ordinaryPAdicL` is canonical). -/
theorem ordinaryInterpolant_unique (sym : ℚ → ℚ) (p : ℕ) [Fact p.Prime] (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (γ : ℤ_[p]ˣ) (L L' : PowerSeries ℤ_[p])
    (hL : IsOrdinaryInterpolant sym p a γ L) (hL' : IsOrdinaryInterpolant sym p a γ L') :
    L = L' := by
  have hunit := (unitRoot_spec p a ha).1
  refine EvalAux.eq_of_eval_eq L L' {j | 2 ≤ j} (Set.infinite_of_not_bddAbove ?_) (fun j hj => hj) ?_
  · rintro ⟨b, hb⟩; have := hb (show b + 2 ∈ {j : ℕ | 2 ≤ j} by simp); omega
  · intro j hj ζ hζ
    have e := (hL j hj ζ hζ).symm.trans (hL' j hj ζ hζ)
    have hα : (algebraMap ℚ_[p] ℂ_[p] ((unitRoot p a : ℤ_[p]) : ℚ_[p])) ^ j ≠ 0 := by
      apply pow_ne_zero
      rw [← EvalAux.ι_apply]
      exact (map_ne_zero_iff _ EvalAux.ι_injective).mpr hunit.ne_zero
    exact mul_left_cancel₀ hα e

/-- §1: uniqueness of the signed series (so `signedPAdicL` is canonical). -/
theorem signedInterpolant_unique (sym : ℚ → ℚ) (p : ℕ) [Fact p.Prime] (e : ℕ) (he : e < 2)
    (γ : ℤ_[p]ˣ) (L L' : PowerSeries ℤ_[p])
    (hL : IsSignedInterpolant sym p e γ L) (hL' : IsSignedInterpolant sym p e γ L') :
    L = L' := by
  have hp := (Fact.out : p.Prime)
  refine EvalAux.eq_of_eval_eq L L' {j | 2 ≤ j ∧ j % 2 = e}
    (Set.infinite_of_not_bddAbove ?_) (fun j hj => hj.1) ?_
  · rintro ⟨b, hb⟩
    have := hb (show 2 * b + 2 + e ∈ {j : ℕ | 2 ≤ j ∧ j % 2 = e} by
      simp only [Set.mem_ofPred_eq]; omega)
    omega
  · rintro j ⟨hj, hje⟩ ζ hζ
    have eq := (hL j hj hje ζ hζ).symm.trans (hL' j hj hje ζ hζ)
    refine mul_left_cancel₀ ?_ eq
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi
    haveI : NeZero ((p ^ i : ℕ) : ℂ_[p]) := ⟨by exact_mod_cast pow_ne_zero _ hp.ne_zero⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    intro h0
    have hr := (Polynomial.isRoot_cyclotomic_iff).mp h0
    have := Nat.pow_right_injective hp.two_le (hr.unique hζ)
    omega

/-- §1: "The series are then integral by the ordinary measure construction" (existence of the
Mazur–Tate–Teitelbaum series in `ℤ_p⟦T⟧`, for good ordinary `p ∤ D`). -/
theorem exists_ordinaryInterpolant (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (D : ℕ) (hD : 0 < D)
    (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n) :
    ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → IsGoodPrime E p → ¬ p ∣ D →
      ¬ (p : ℤ) ∣ ap E p → ∀ γ : ℤ_[p]ˣ, IsTopGenerator p γ →
        ∃ L, IsOrdinaryInterpolant (modSymRat E F) p (ap E p) γ L := by
  sorry

/-- §1: "... and [Po, Remark 5.5 and Theorem 5.6]" (existence of Pollack's signed series in
`ℤ_p⟦T⟧`, for good supersingular `p ∤ D` with `a_p = 0`). -/
theorem exists_signedInterpolant (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (D : ℕ) (hD : 0 < D)
    (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n) :
    ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → IsGoodPrime E p → ¬ p ∣ D →
      ap E p = 0 → ∀ e < 2, ∀ γ : ℤ_[p]ˣ, IsTopGenerator p γ →
        ∃ L, IsSignedInterpolant (modSymRat E F) p e γ L := by
  sorry

lemma mem_Delta {p j : ℕ} {η : (ZMod (p ^ j))ˣ} : η ∈ Delta p j ↔ η ^ (p - 1) = 1 := by
  simp [Delta, MonoidHom.mem_ker]

lemma card_units_pow (p j : ℕ) [hp : Fact p.Prime] (hj : 1 ≤ j) :
    Nat.card (ZMod (p ^ j))ˣ = p ^ (j - 1) * (p - 1) := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp.out (by omega)]

lemma pow_eq_one_of_red (p j : ℕ) [hp : Fact p.Prime] (hj : 1 ≤ j) (κ : (ZMod (p ^ j))ˣ)
    (hκ : ZMod.unitsMap (dvd_pow_self p (by omega : j ≠ 0)) κ = 1) : κ ^ (p ^ (j - 1)) = 1 := by
  set f := ZMod.unitsMap (dvd_pow_self p (by omega : j ≠ 0))
  have hs : Function.Surjective f := ZMod.unitsMap_surjective _
  have hc := Subgroup.card_ker_mul_card_of_surjective (f := f) hs
  rw [card_units_pow p j hj] at hc
  have hp1 : Nat.card (ZMod p)ˣ = p - 1 := by
    simpa using card_units_pow p 1 le_rfl
  rw [hp1] at hc
  have hpos : 0 < p - 1 := by have := hp.out.two_le; omega
  have hker : Nat.card f.ker = p ^ (j - 1) := Nat.eq_of_mul_eq_mul_right hpos hc
  have h := pow_card_eq_one' (G := f.ker) (x := ⟨κ, hκ⟩)
  rw [hker] at h
  simpa using congrArg Subtype.val h

lemma coprime_pred_pow (p n : ℕ) [hp : Fact p.Prime] : Nat.Coprime (p - 1) (p ^ n) := by
  apply Nat.Coprime.pow_right
  have h2 := hp.out.two_le
  have : Nat.Coprime (p - 1) (p - 1 + 1) := by simp
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- §1: "Reduction identifies `Δ` with its counterpart at any lower positive exponent." -/
theorem delta_reduction_bijective (p : ℕ) [Fact p.Prime] (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    Set.BijOn (ZMod.unitsMap (pow_dvd_pow p hij)) (Delta p j) (Delta p i) := by
  have hp := (Fact.out : p.Prime)
  set r := ZMod.unitsMap (pow_dvd_pow p hij)
  refine ⟨?_, ?_, ?_⟩
  · intro η hη
    simp only [SetLike.mem_coe, mem_Delta] at *
    rw [← map_pow, hη, map_one]
  · intro η hη η' hη' he
    simp only [SetLike.mem_coe, mem_Delta] at hη hη'
    set κ := η * η'⁻¹
    have h1 : κ ^ (p - 1) = 1 := by simp [κ, mul_pow, inv_pow, hη, hη']
    have hrκ : r κ = 1 := by simp [κ, he]
    have h2 : κ ^ (p ^ (j - 1)) = 1 := by
      apply pow_eq_one_of_red p j (by omega)
      have : ZMod.unitsMap (dvd_pow_self p (by omega : j ≠ 0)) =
          (ZMod.unitsMap (dvd_pow_self p (by omega : i ≠ 0))).comp r := by
        simp [r, ZMod.unitsMap_comp]
      rw [this, MonoidHom.comp_apply, hrκ, map_one]
    have h3 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
    rw [coprime_pred_pow p (j - 1), pow_one] at h3
    simpa [κ, mul_inv_eq_one] using h3
  · intro ξ hξ
    simp only [SetLike.mem_coe, mem_Delta] at hξ
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (pow_dvd_pow p hij) ξ
    refine ⟨u ^ (p ^ (j - 1)), ?_, ?_⟩
    · simp only [SetLike.mem_coe, mem_Delta]
      rw [← pow_mul, ← card_units_pow p j (by omega), pow_card_eq_one']
    · show r (u ^ _) = ξ
      rw [map_pow, hu]
      have hmod : p ^ (j - 1) ≡ 1 [MOD orderOf ξ] := by
        apply Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hξ)
        have : 1 ≡ p [MOD p - 1] := (Nat.modEq_iff_dvd' hp.one_le).mpr dvd_rfl
        simpa using (this.pow (j - 1)).symm
      rw [pow_eq_pow_iff_modEq.mpr hmod, pow_one]

lemma not_mem_two_of_topGen (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (γ : ℤ_[p]ˣ)
    (hγ : IsTopGenerator p γ) : γ ∈ TauCeti.unitsPrincipal p 1 ∧ γ ∉ TauCeti.unitsPrincipal p 2 := by
  obtain ⟨h1, hcl⟩ := hγ
  refine ⟨h1, fun h2 => ?_⟩
  set U1 := TauCeti.unitsPrincipal p 1
  set H := (TauCeti.unitsPrincipal p 2).subgroupOf U1
  have hHc : IsClosed (H : Set U1) := by
    have := (TauCeti.isClosed_unitsPrincipal p 2).preimage (continuous_subtypeVal (p := fun x : ℤ_[p]ˣ => x ∈ U1))
    simpa [H, Subgroup.coe_subgroupOf] using this
  have hle : Subgroup.closure ({⟨γ, h1⟩} : Set U1) ≤ H := by
    rw [Subgroup.closure_le, Set.singleton_subset_iff]
    simpa [H, Subgroup.mem_subgroupOf] using h2
  have htop : (⊤ : Subgroup U1) ≤ H := hcl ▸ Subgroup.topologicalClosure_minimal _ hle hHc
  have hU : U1 ≤ TauCeti.unitsPrincipal p 2 := fun x hx => by
    have := htop (Subgroup.mem_top ⟨x, hx⟩)
    simpa [H, Subgroup.mem_subgroupOf] using this
  have heq : TauCeti.unitsPrincipal p 1 = TauCeti.unitsPrincipal p 2 :=
    le_antisymm hU (TauCeti.unitsPrincipal_antitone p (by norm_num))
  have := TauCeti.unitsPrincipal_injective (p := p) hp heq
  omega

lemma card_Delta (p j : ℕ) [Fact p.Prime] (hj : 1 ≤ j)
    (hbij : Set.BijOn (ZMod.unitsMap (pow_dvd_pow p hj)) (Delta p j) (Delta p 1)) :
    Nat.card (Delta p j) = p - 1 := by
  have h1 : Nat.card (Delta p j) = Nat.card (Delta p 1) := by
    exact Nat.card_congr hbij.equiv
  rw [h1]
  have htop : Delta p 1 = ⊤ := by
    ext η
    simp only [mem_Delta, Subgroup.mem_top, iff_true]
    have : Nat.card (ZMod (p ^ 1))ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, pow_one,
        Nat.totient_prime (Fact.out)]
    rw [← this]; exact pow_card_eq_one'
  rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, pow_one,
    Nat.totient_prime (Fact.out)]

/-- §1: "The image of the chosen generator generates the cyclic group `G/Δ` of order
`p^{j-1}`." -/
theorem generator_generates_quotient (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (γ : ℤ_[p]ˣ)
    (hγ : IsTopGenerator p γ) (j : ℕ) (hj : 2 ≤ j) :
    Nat.card ((ZMod (p ^ j))ˣ ⧸ Delta p j) = p ^ (j - 1) ∧
      Subgroup.zpowers (QuotientGroup.mk (s := Delta p j)
        (Units.map (PadicInt.toZModPow j).toMonoidHom γ)) = ⊤ := by
  have hbij := delta_reduction_bijective p 1 j le_rfl (by omega)
  have hpp := (Fact.out : p.Prime)
  obtain ⟨h1, h2⟩ := not_mem_two_of_topGen p hp γ hγ
  set g := Units.map (PadicInt.toZModPow j).toMonoidHom γ
  have hgpow : ∀ n : ℕ, g ^ n = 1 ↔ γ ^ n ∈ TauCeti.unitsPrincipal p j := by
    intro n
    rw [TauCeti.mem_unitsPrincipal_iff_toZModPow, ← map_pow, Units.ext_iff]
    simp
  have hG : Nat.card (ZMod (p ^ j))ˣ = p ^ (j - 1) * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hpp (by omega)]
  have hD := card_Delta p j (by omega) hbij
  have hpos : 0 < p - 1 := by have := hpp.two_le; omega
  have hQ : Nat.card ((ZMod (p ^ j))ˣ ⧸ Delta p j) = p ^ (j - 1) := by
    have := (Delta p j).card_mul_index
    rw [hD, hG] at this
    rw [← Subgroup.index_eq_card]
    exact Nat.eq_of_mul_eq_mul_left hpos (this.trans (mul_comm _ _))
  refine ⟨hQ, ?_⟩
  set x : (ZMod (p ^ j))ˣ ⧸ Delta p j := QuotientGroup.mk g
  have hx : orderOf x = p ^ (j - 2 + 1) := by
    apply orderOf_eq_prime_pow
    · intro hc
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_Delta, ← pow_mul, hgpow] at hc
      -- γ^(p^(j-2)) ∉ U_j, but γ^(p^(j-2)*(p-1)) ∈ U_j
      have hn := TauCeti.pow_pow_notMem_unitsPrincipal (p := p) (f := 1) one_pos
        (fun h => absurd h hp) h1 h2 (j - 2)
      rw [show 1 + (j - 2) + 1 = j by omega] at hn
      apply hn
      have hm := TauCeti.pow_pow_mem_unitsPrincipal (p := p) (f := 1) one_pos h1 (j - 1)
      rw [show 1 + (j - 1) = j by omega] at hm
      -- gcd(p^(j-2)(p-1), p^(j-1)) = p^(j-2)
      have hgcd : Nat.gcd (p ^ (j - 2) * (p - 1)) (p ^ (j - 1)) = p ^ (j - 2) := by
        rw [show j - 1 = (j - 2) + 1 by omega, pow_succ, Nat.gcd_mul_left]
        rw [Nat.Coprime.gcd_eq_one, mul_one]
        have : Nat.Coprime (p - 1) (p - 1 + 1) := by simp
        rwa [Nat.sub_add_cancel hpp.one_le] at this
      set K := TauCeti.unitsPrincipal p j
      have hq : ((QuotientGroup.mk γ : ℤ_[p]ˣ ⧸ K) ^ (p ^ (j - 2))) = 1 := by
        have e := pow_gcd_eq_one.mpr ⟨(by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hc :
          (QuotientGroup.mk γ : ℤ_[p]ˣ ⧸ K) ^ (p ^ (j - 2) * (p - 1)) = 1),
          (by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hm)⟩
        rwa [hgcd] at e
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_Delta, ← pow_mul, hgpow]
      have hm := TauCeti.pow_pow_mem_unitsPrincipal (p := p) (f := 1) one_pos h1 (j - 1)
      rw [show 1 + (j - 1) = j by omega, show j - 2 + 1 = j - 1 by omega] at *
      rw [pow_mul]; exact (TauCeti.unitsPrincipal p j).pow_mem hm _
  have : Finite ((ZMod (p ^ j))ˣ ⧸ Delta p j) := inferInstance
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, hx, hQ, show j - 2 + 1 = j - 1 by omega]

namespace XAux

/-- number of Dirichlet characters trivial on a subgroup -/
lemma card_trivialOn (n : ℕ) [NeZero n] (H : Subgroup (ZMod n)ˣ) :
    Nat.card {χ : DirichletCharacter ℂ n // ∀ h ∈ H, χ (h : ZMod n) = 1} = H.index := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod n)ˣ) := inferInstance
  rw [Subgroup.index_eq_card, ← CommGroup.card_domRestrictHom_ker (M := ℂ) H]
  refine Nat.card_congr ?_
  refine (MulChar.equivToUnitHom.subtypeEquiv ?_)
  intro χ
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    ext ⟨x, hx⟩
    show (χ.toUnitHom x : ℂ) = 1
    rw [MulChar.coe_toUnitHom]; exact h x hx
  · intro h x hx
    have := congrArg (fun φ => ((φ ⟨x, hx⟩ : ℂˣ) : ℂ)) h
    change (χ.toUnitHom x : ℂ) = 1 at this
    rwa [MulChar.coe_toUnitHom] at this

variable {p : ℕ} [hpf : Fact p.Prime]

lemma neg_one_mem_Delta (hp : p ≠ 2) (j : ℕ) : (-1 : (ZMod (p ^ j))ˣ) ∈ Delta p j := by
  rw [mem_Delta]
  apply Even.neg_one_pow
  have ho : Odd p := hpf.out.odd_of_ne_two hp
  obtain ⟨k, hk⟩ := ho
  exact ⟨k, by omega⟩

lemma pow_mem_Delta (j : ℕ) (hj : 1 ≤ j) (a : (ZMod (p ^ j))ˣ) : a ^ (p ^ (j - 1)) ∈ Delta p j := by
  rw [mem_Delta, ← pow_mul, ← card_units_pow p j hj, pow_card_eq_one']

lemma card_ker_red (j : ℕ) (hj : 2 ≤ j) : Nat.card (redUnits p j).ker = p := by
  have h := Subgroup.card_ker_mul_card_of_surjective (f := redUnits p j)
    (ZMod.unitsMap_surjective _)
  rw [card_units_pow p j (by omega), card_units_pow p (j - 1) (by omega)] at h
  have hp := hpf.out
  have hpos : 0 < p ^ (j - 1 - 1) * (p - 1) :=
    Nat.mul_pos (pow_pos hp.pos _) (by have := hp.two_le; omega)
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h, ← mul_assoc, ← pow_succ']
  congr 2; omega

lemma exists_gen (j : ℕ) (hj : 2 ≤ j) (hp : p ≠ 2) :
    ∃ g : (ZMod (p ^ j))ˣ, g ^ (p ^ (j - 2)) ∈ (redUnits p j).ker ∧ g ^ (p ^ (j - 2)) ≠ 1 := by
  obtain ⟨u, hu1, hu2⟩ := TauCeti.exists_mem_unitsPrincipal_and_notMem_succ_of_pos (p := p)
    (f := 1) one_pos
  refine ⟨Units.map (PadicInt.toZModPow j).toMonoidHom u, ?_, ?_⟩
  · have hm := TauCeti.pow_pow_mem_unitsPrincipal (p := p) one_pos hu1 (j - 2)
    rw [TauCeti.mem_unitsPrincipal_iff_toZModPow, show 1 + (j - 2) = j - 1 by omega] at hm
    have e : ∀ y, ZMod.castHom (pow_dvd_pow p (Nat.sub_le j 1)) (ZMod (p ^ (j - 1)))
        (PadicInt.toZModPow j y) = PadicInt.toZModPow (j - 1) y :=
      fun y => RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (j - 1) j (by omega)) y
    rw [MonoidHom.mem_ker, ← map_pow, Units.ext_iff, redUnits, ZMod.unitsMap_val, Units.coe_map,
      Units.val_one, ← hm]
    exact e _
  · have hn := TauCeti.pow_pow_notMem_unitsPrincipal (p := p) (f := 1) one_pos
      (fun h => absurd h hp) hu1 hu2 (j - 2)
    rw [show 1 + (j - 2) + 1 = j by omega, TauCeti.mem_unitsPrincipal_iff_toZModPow] at hn
    intro h
    apply hn
    have := congrArg Units.val h
    simpa [← map_pow] using this

lemma ker_pow (j : ℕ) (hj : 2 ≤ j) (hp : p ≠ 2) (κ : (ZMod (p ^ j))ˣ)
    (hκ : κ ∈ (redUnits p j).ker) : ∃ b : (ZMod (p ^ j))ˣ, κ = b ^ (p ^ (j - 2)) := by
  obtain ⟨g, hg1, hg2⟩ := exists_gen j hj hp
  set K := (redUnits p j).ker
  set x : K := ⟨_, hg1⟩
  have hx1 : x ≠ 1 := fun h => hg2 (congrArg Subtype.val h)
  have hcard := card_ker_red (p := p) j hj
  have hord : orderOf x = p := by
    have hd := orderOf_dvd_natCard x
    rw [hcard] at hd
    rcases (Nat.dvd_prime hpf.out).mp hd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hx1
    · exact h
  have : Finite K := inferInstance
  have htop : Subgroup.zpowers x = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (⟨κ, hκ⟩ : K))
  refine ⟨g ^ m, ?_⟩
  have := congrArg Subtype.val hm
  simp only [Subgroup.coe_zpow, x] at this
  rw [← this, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

/-- characters factoring through `p^(j-1)` -/
lemma not_primitive_iff (j : ℕ) (hj : 1 ≤ j) (χ : DirichletCharacter ℂ (p ^ j)) :
    ¬ χ.IsPrimitive ↔ χ.FactorsThrough (p ^ (j - 1)) := by
  have hp := hpf.out
  constructor
  · intro hnp
    obtain ⟨i, hi, hci⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
    have hij : i ≠ j := fun h => hnp (by rw [DirichletCharacter.isPrimitive_def, hci, h])
    have hdvd : p ^ i ∣ p ^ (j - 1) := pow_dvd_pow p (by omega)
    have hf := χ.factorsThrough_conductor
    rw [hci, DirichletCharacter.factorsThrough_iff_ker_unitsMap (pow_dvd_pow p hi)] at hf
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (pow_dvd_pow p (Nat.sub_le j 1))]
    refine le_trans (fun x hx => ?_) hf
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [← ZMod.unitsMap_comp hdvd (pow_dvd_pow p (Nat.sub_le j 1)), MonoidHom.comp_apply, hx,
      map_one]
  · intro hf hprim
    have h1 : χ.conductor ≤ p ^ (j - 1) := Nat.sInf_le hf
    rw [DirichletCharacter.isPrimitive_def] at hprim
    rw [hprim] at h1
    have := Nat.pow_lt_pow_right hp.one_lt (show j - 1 < j by omega)
    omega

lemma index_Delta (j : ℕ) (hj : 1 ≤ j) : (Delta p j).index = p ^ (j - 1) := by
  have h := (Delta p j).card_mul_index
  rw [card_Delta p j hj (delta_reduction_bijective p 1 j le_rfl hj),
    card_units_pow p j hj] at h
  have hpos : 0 < p - 1 := by have := hpf.out.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos (h.trans (mul_comm _ _))

open ComplexConjugate in
lemma gauss_inv_eq_conj {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (he : χ (-1) = 1) :
    gaussSum χ⁻¹ ZMod.stdAddChar = conj (gaussSum χ ZMod.stdAddChar) := by
  have hψ : ∀ a : ZMod N, conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
    intro a
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
  have hinv : χ⁻¹ (-1) = 1 := by rw [← MulChar.star_apply', he, star_one]
  unfold gaussSum
  rw [map_sum]
  simp_rw [map_mul, hψ, ← MulChar.star_apply']
  simp only [MulChar.star_apply']
  refine (Fintype.sum_equiv (Equiv.neg _) _ _ fun a => ?_)
  simp only [Equiv.neg_apply, neg_neg]
  rw [show -a = -1 * a by ring, map_mul, he, one_mul, starRingEnd_apply, MulChar.star_apply']

end XAux

/-- §1: "They are even and have order `p^{j-1}`", and `|𝒳| = p^{j-2}(p-1)`,
`τ(χ)τ(χ̄) = q`. -/
theorem Xchars_facts (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) :
    (Xchars p j).card = p ^ (j - 2) * (p - 1) ∧
      ∀ χ ∈ Xchars p j, χ.Even ∧ orderOf χ = p ^ (j - 1) ∧
        tau χ * tau χ⁻¹ = (p ^ j : ℂ) := by
  have hpp := (Fact.out : p.Prime)
  have hmem : ∀ χ, χ ∈ Xchars p j ↔ χ.IsPrimitive ∧ ∀ η ∈ Delta p j, χ (η : ZMod (p ^ j)) = 1 := by
    intro χ; simp [Xchars]
  set H := (Delta p (j - 1)).comap (redUnits p j)
  have hbij := delta_reduction_bijective p (j - 1) j (by omega) (Nat.sub_le j 1)
  have htrivH : ∀ χ : DirichletCharacter ℂ (p ^ j), (∀ h ∈ H, χ (h : ZMod (p ^ j)) = 1) ↔
      ((∀ η ∈ Delta p j, χ (η : ZMod (p ^ j)) = 1) ∧ χ.FactorsThrough (p ^ (j - 1))) := by
    intro χ
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (pow_dvd_pow p (Nat.sub_le j 1))]
    constructor
    · intro h
      refine ⟨fun η hη => h η (hbij.mapsTo hη), fun κ hκ => ?_⟩
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
      apply h
      show redUnits p j κ ∈ Delta p (j - 1)
      rw [show redUnits p j κ = 1 from hκ]; exact one_mem _
    · rintro ⟨h1, h2⟩ a ha
      obtain ⟨η, hη, hηa⟩ := hbij.surjOn ha
      have hκ : η⁻¹ * a ∈ (ZMod.unitsMap (pow_dvd_pow p (Nat.sub_le j 1))).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv]
        change (ZMod.unitsMap _ η)⁻¹ * redUnits p j a = 1
        rw [hηa]; exact inv_mul_cancel _
      have h3 := h2 hκ
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at h3
      have : a = η * (η⁻¹ * a) := by group
      rw [this, Units.val_mul, map_mul, h1 η hη, h3, one_mul]
  refine ⟨?_, fun χ hχ => ?_⟩
  · -- counting
    have hX : ((Xchars p j : Set (DirichletCharacter ℂ (p ^ j)))) =
        {χ | ∀ η ∈ Delta p j, χ (η : ZMod (p ^ j)) = 1} \ {χ | ∀ h ∈ H, χ (h : ZMod (p ^ j)) = 1} := by
      ext χ
      simp only [Finset.mem_coe, hmem, Set.mem_sdiff, Set.mem_ofPred_eq, htrivH,
        XAux.not_primitive_iff j (by omega) χ |>.symm]
      tauto
    have hsub : {χ : DirichletCharacter ℂ (p ^ j) | ∀ h ∈ H, χ (h : ZMod (p ^ j)) = 1} ⊆
        {χ | ∀ η ∈ Delta p j, χ (η : ZMod (p ^ j)) = 1} := fun χ hχ => ((htrivH χ).mp hχ).1
    rw [← Set.ncard_coe_finset, hX, Set.ncard_sdiff hsub (Set.toFinite _),
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Set.coe_setOf, Set.coe_setOf,
      XAux.card_trivialOn, XAux.card_trivialOn]
    simp only [H]
    rw [Subgroup.index_comap_of_surjective _ (f := redUnits p j)
        (ZMod.unitsMap_surjective _), XAux.index_Delta j (by omega), XAux.index_Delta (j - 1) (by omega)]
    rw [show j - 1 = (j - 2) + 1 by omega, pow_succ, show j - 2 + 1 - 1 = j - 2 by omega]
    rw [Nat.mul_sub, mul_one]
  · rw [hmem] at hχ
    obtain ⟨hprim, htriv⟩ := hχ
    have heven : χ (-1) = 1 := by
      simpa using htriv _ (XAux.neg_one_mem_Delta hp j)
    refine ⟨heven, ?_, ?_⟩
    · have hfin : χ ^ (p ^ (j - 2 + 1)) = 1 := by
        refine MulChar.ext fun a => ?_
        rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val,
          show j - 2 + 1 = j - 1 by omega]
        exact htriv _ (XAux.pow_mem_Delta j (by omega) a)
      have hnot : ¬ χ ^ (p ^ (j - 2)) = 1 := by
        intro h
        apply (XAux.not_primitive_iff j (by omega) χ).mpr ?_ hprim
        rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (pow_dvd_pow p (Nat.sub_le j 1))]
        intro κ hκ
        obtain ⟨b, rfl⟩ := XAux.ker_pow j hj hp κ hκ
        rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one,
          Units.val_pow_eq_pow_val, map_pow, ← MulChar.pow_apply_coe, h, MulChar.one_apply_coe]
      rw [orderOf_eq_prime_pow hnot hfin, show j - 2 + 1 = j - 1 by omega]
    · unfold tau
      rw [XAux.gauss_inv_eq_conj χ heven, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        DirichletCharacter.norm_gaussSum_stdAddChar hprim]
      push_cast
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast; ring

namespace BirchAux
open scoped ZMod
variable {M : ℕ} [NeZero M] (F : Newform M 2)

/-- `Λ(x) = ∫_0^∞ f(x + it) dt` -/
noncomputable def Lam (x : ℚ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (F.toCuspForm : ℍ → ℂ) (ofComplex ((x : ℂ) + (t : ℂ) * I))

lemma twistedL_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    twistedL F ψ = 2 * Real.pi * (q : ℂ)⁻¹ *
      ∑ a : ZMod q, 𝓕 (fun x : ZMod q => ψ x) a *
        Lam F ((a.val : ℚ) / q) := by
  unfold twistedL
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero, CuspForm.Λ_eq_mellin, Gammaℂ_one]
  have hint : Set.EqOn (fun t : ℝ => (t : ℂ) ^ ((1 : ℂ) - 1) •
      (CuspForm.twist (L := M * q * q) (fun x : ZMod q => ψ x) (Dvd.intro q rfl)
        (Dvd.intro_left M (by ring)) F.toCuspForm) (ofComplex (I * t)))
      (fun t : ℝ => (q : ℂ)⁻¹ * ∑ a : ZMod q, 𝓕 (fun x : ZMod q => ψ x) a *
        (F.toCuspForm : ℍ → ℂ) (ofComplex ((((a.val : ℚ) / q : ℚ) : ℂ) + (t : ℂ) * I)))
      (Set.Ioi 0) := by
    intro t ht
    simp only [sub_self, cpow_zero, one_smul]
    rw [CuspForm.twist_apply]
    congr 2; ext a; congr 2
    ext
    rw [ofComplex_apply_of_im_pos (by simpa using ht), ofComplex_apply_of_im_pos (by simpa using ht)]
    simp only [coe_vadd]
    push_cast
    ring_nf
  rw [mellin, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hint,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
  · simp only [MeasureTheory.integral_const_mul, Lam]
    rw [one_div, div_inv_eq_mul]
    ring
  · intro a _
    exact (integrableOn_modSym E F _).const_mul _

lemma Lam_neg (hχ : F.χ = 1) (x : ℚ) : Lam F (-x) = starRingEnd ℂ (Lam F x) := by
  unfold Lam
  rw [← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  have h1 : ∀ τ : ℍ, (F.toCuspForm : ℍ → ℂ) τ =
      starRingEnd ℂ ((F.toCuspForm : ℍ → ℂ) (UpperHalfPlane.J • τ)) := fun τ => by
    conv_lhs => rw [← F.conj_eq_self_of_χ_eq_one hχ]
    rw [Newform.toCuspForm_conj, CuspForm.conj_apply]
  rw [h1]
  congr 2
  ext
  rw [UpperHalfPlane.coe_J_smul, ofComplex_apply_of_im_pos (by simpa using ht'),
    ofComplex_apply_of_im_pos (by simpa using ht')]
  simp [map_add, map_mul, conj_ofReal, conj_I]
  ring

lemma Lam_add_one (x : ℚ) : Lam F (x + 1) = Lam F x := by
  unfold Lam
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex (h := 1) F.toCuspForm
    (TauCeti.one_mem_strictPeriods_Gamma1_map M)
  have := hper ((x : ℂ) + (t : ℂ) * I)
  simp only [Function.comp_apply] at this
  rw [← this]; congr 2; push_cast; ring

lemma sum_re (hχ : F.χ = 1) {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (he : χ (-1) = 1) :
    ∑ a : ZMod q, χ a * Lam F ((a.val : ℚ) / q) =
      ∑ a : ZMod q, χ a * ((Lam F ((a.val : ℚ) / q)).re : ℂ) := by
  set S := ∑ a : ZMod q, χ a * Lam F ((a.val : ℚ) / q)
  have hneg : ∀ a : ZMod q, χ a * Lam F (((-a).val : ℚ) / q) =
      χ a * starRingEnd ℂ (Lam F ((a.val : ℚ) / q)) := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · have : ¬ IsUnit (0 : ZMod q) := by
        have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq.ne'
        exact not_isUnit_zero
      simp [χ.map_nonunit this]
    · have : NeZero a := ⟨ha⟩
      rw [ZMod.val_neg_of_ne_zero]
      have hle : a.val ≤ q := (ZMod.val_lt a).le
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
      have : ((q - a.val : ℕ) : ℚ) / q = -((a.val : ℚ) / q) + 1 := by
        rw [Nat.cast_sub hle]; field_simp; ring
      rw [this, Lam_add_one, Lam_neg F hχ]
  have hS : S = ∑ a : ZMod q, χ a * starRingEnd ℂ (Lam F ((a.val : ℚ) / q)) := by
    rw [← Finset.sum_congr rfl fun a _ => hneg a]
    refine (Fintype.sum_equiv (Equiv.neg _) _ _ fun a => ?_)
    simp only [Equiv.neg_apply, neg_neg]
    rw [show χ (-a) = χ a by rw [show -a = -1 * a by ring, map_mul, he, one_mul]]
  have : ∀ z : ℂ, ((z.re : ℝ) : ℂ) = (z + starRingEnd ℂ z) / 2 := fun z => by
    rw [Complex.add_conj]; push_cast; ring
  simp_rw [this]
  simp_rw [mul_div_assoc', mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [← hS]; ring

end BirchAux

open BirchAux in
open scoped ZMod in
/-- §1, (birch): `∑_{aΔ ∈ G/Δ} S(a) χ(a) = τ(χ) L(E, χ̄, 1)/Ω` (sum over cosets written as
`(p-1)⁻¹ ∑_{a ∈ G}`, since `S` is constant on cosets and `χ` is trivial on `Δ`, `|Δ| = p-1`). -/
theorem birch (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (hF : E.IsNewformOf F) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j)
    (χ : DirichletCharacter ℂ (p ^ j)) (hχ : χ ∈ Xchars p j) :
    (∑ a : (ZMod (p ^ j))ˣ, (S E F p j a : ℂ) * χ a) / (p - 1 : ℂ) =
      tau χ * twistedL F χ⁻¹ / (period E : ℂ) := by
  have hpp := (Fact.out : p.Prime)
  have hFχ : F.χ = 1 := hF.χ_eq_one
  obtain ⟨-, hfacts⟩ := Xchars_facts p hp j hj
  obtain ⟨heven, -, htau⟩ := hfacts χ hχ
  have hmem : χ.IsPrimitive ∧ ∀ η ∈ Delta p j, χ (η : ZMod (p ^ j)) = 1 := by
    simpa [Xchars] using hχ
  obtain ⟨hprim, htriv⟩ := hmem
  have hq1 : 1 < p ^ j := Nat.one_lt_pow (by omega) hpp.one_lt
  -- the modular symbol through `Lam`
  have hms : ∀ x : ℚ, (modSym E F x : ℂ) = 2 * Real.pi * ((Lam F x).re : ℂ) / (period E : ℂ) := by
    intro x
    unfold modSym Lam
    push_cast
    rw [show ((2 : ℂ) * Real.pi * ∫ t in Set.Ioi (0 : ℝ), (F.toCuspForm : ℍ → ℂ)
        (ofComplex ((x : ℂ) + (t : ℂ) * I))).re = 2 * Real.pi * (∫ t in Set.Ioi (0 : ℝ),
        (F.toCuspForm : ℍ → ℂ) (ofComplex ((x : ℂ) + (t : ℂ) * I))).re by
      rw [show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]]
    push_cast; ring
  set xq : ZMod (p ^ j) → ℚ := fun a => (a.val : ℚ) / ((p ^ j : ℕ) : ℚ)
  -- the sum over `G` of `S(a) χ(a)`
  have hcardΔ : ((Delta p j : Set (ZMod (p ^ j))ˣ).toFinset.card : ℂ) = (p : ℂ) - 1 := by
    have h := card_Delta p j (by omega) (delta_reduction_bijective p 1 j le_rfl (by omega))
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    rw [show Nat.card (Delta p j : Set (ZMod (p ^ j))ˣ) = Nat.card (Delta p j) from rfl, h,
      Nat.cast_sub hpp.one_le, Nat.cast_one]
  have hsumS : ∑ a : (ZMod (p ^ j))ˣ, (S E F p j a : ℂ) * χ a =
      ((p : ℂ) - 1) * ∑ b : (ZMod (p ^ j))ˣ, (modSym E F (xq b) : ℂ) * χ b := by
    unfold S
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← hcardΔ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun η hη => ?_
    have hη' : η ∈ Delta p j := by simpa using hη
    refine Fintype.sum_equiv (Equiv.mulLeft η) _ _ fun a => ?_
    have hc : χ (((η * a : (ZMod (p ^ j))ˣ)) : ZMod (p ^ j)) = χ a := by
      rw [Units.val_mul, map_mul, htriv η hη', one_mul]
    simp only [Equiv.coe_mulLeft, xq]
    rw [hc]; push_cast; rfl
  -- units versus all residues
  have hunits : ∀ g : ZMod (p ^ j) → ℂ, ∑ b : (ZMod (p ^ j))ˣ, g b * χ b = ∑ a : ZMod (p ^ j), g a * χ a := by
    intro g
    symm
    rw [← Finset.sum_filter_of_ne (p := IsUnit) (fun a _ h => by
      by_contra hu; exact h (by rw [χ.map_nonunit hu, mul_zero]))]
    refine Finset.sum_bij' (fun a ha => IsUnit.unit (Finset.mem_filter.mp ha).2)
      (fun u _ => (u : ZMod (p ^ j))) (fun a _ => Finset.mem_univ _) (fun u _ => by simp)
      (fun a ha => by simp) (fun u _ => by simp) (fun a ha => by simp)
  -- the right-hand side
  have hR : tau χ * twistedL F χ⁻¹ =
      2 * Real.pi * ∑ a : ZMod (p ^ j), χ a * Lam F (xq a) := by
    rw [twistedL_eq F E]
    have hF' : ∀ a : ZMod (p ^ j), 𝓕 (fun x : ZMod (p ^ j) => χ⁻¹ x) a = χ a * tau χ⁻¹ := by
      intro a
      rw [show (fun x : ZMod (p ^ j) => χ⁻¹ x) = ⇑χ⁻¹ from rfl,
        hprim.inv.fourierTransform_eq_inv_mul_gaussSum, inv_inv,
        show -a = -1 * a by ring, map_mul, heven, one_mul]
      rfl
    simp_rw [hF']
    have hq0 : ((p ^ j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (p ^ j))
    calc tau χ * (2 * Real.pi * ((p ^ j : ℕ) : ℂ)⁻¹ * ∑ a : ZMod (p ^ j), χ a * tau χ⁻¹ * Lam F (xq a))
        = 2 * Real.pi * ((p ^ j : ℕ) : ℂ)⁻¹ * (tau χ * tau χ⁻¹) * ∑ a : ZMod (p ^ j), χ a * Lam F (xq a) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by
          rw [htau]; push_cast
          have hpj : (p : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpp.ne_zero)
          field_simp
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hpp.one_lt.ne'
  rw [hsumS, hR, sum_re F hFχ hq1 χ heven, mul_div_cancel_left₀ _ hp1,
    hunits (fun a => (modSym E F (xq a) : ℂ))]
  simp_rw [hms]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

namespace GapAux
variable {p : ℕ} [hpf : Fact p.Prime]

lemma coeff_periodic (N : ℕ) (hN : 1 ≤ N) (Q : (ZMod p)[X]) (hdeg : Q.natDegree < p ^ N)
    (hdiv : cyclotomic (p ^ N) (ZMod p) ∣ Q) (k : ℕ) (hk : k < p ^ N) :
    Q.coeff k = Q.coeff (k % p ^ (N - 1)) := by
  have hp := hpf.out
  obtain ⟨B, rfl⟩ := hdiv
  set m := p ^ (N - 1)
  have hm : 0 < m := pow_pos hp.pos _
  have hpm : p ^ N = p * m := by rw [← pow_succ']; congr 1; omega
  have hΦ : (cyclotomic (p ^ N) (ZMod p)) = ∑ i ∈ Finset.range p, (X ^ m) ^ i := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simpa [m] using cyclotomic_prime_pow_eq_geom_sum (R := ZMod p) hp (n := n)
  have hBdeg : ∀ t, m ≤ t → B.coeff t = 0 := by
    intro t ht
    rcases eq_or_ne B 0 with rfl | hB
    · simp
    apply coeff_eq_zero_of_natDegree_lt
    have hmon : (cyclotomic (p ^ N) (ZMod p)).Monic := cyclotomic.monic _ _
    rw [hmon.natDegree_mul' (by simpa [hmon.leadingCoeff] using hB), natDegree_cyclotomic,
      Nat.totient_prime_pow hp (by omega)] at hdeg
    have : p ^ (N - 1) * (p - 1) + m = p ^ N := by
      rw [hpm]; have := hp.two_le
      rw [show p * m = (p - 1) * m + m by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hp.pos)]]
      ring
    omega
  have key : ∀ t, t < p * m → (cyclotomic (p ^ N) (ZMod p) * B).coeff t = B.coeff (t % m) := by
    intro t ht
    rw [hΦ, Finset.sum_mul, Polynomial.finsetSum_coeff]
    simp_rw [← pow_mul, coeff_X_pow_mul']
    rw [Finset.sum_eq_single (t / m)]
    · rw [if_pos (by rw [mul_comm]; exact Nat.div_mul_le_self t m), Nat.mod_eq_sub_div_mul, mul_comm]
    · intro l _ hl
      split_ifs with hle
      · apply hBdeg
        have : l < t / m := by
          rcases lt_or_gt_of_ne hl with h | h
          · exact h
          · exfalso
            have : (t / m + 1) * m ≤ m * l := by rw [mul_comm m]; exact Nat.mul_le_mul_right m h
            have := Nat.lt_div_mul_add (a := t) hm
            nlinarith
        have h2 : m * (l + 1) ≤ t := by
          calc m * (l + 1) ≤ m * (t / m) := Nat.mul_le_mul_left m this
            _ ≤ t := Nat.mul_div_le t m
        rw [mul_add, mul_one] at h2
        omega
      · rfl
    · intro h; exfalso; apply h
      rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  rw [hpm] at hk
  rw [key k hk, key _ (lt_of_lt_of_le (Nat.mod_lt _ hm) (Nat.le_mul_of_pos_left m hp.pos)),
    Nat.mod_mod]

lemma norm_intCast_le (c : ℤ) : ‖(c : ℂ_[p])‖ ≤ 1 := by
  rw [show (c : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (c : ℚ_[p]) by simp, norm_algebraMap']
  exact Padic.norm_int_le_one c

lemma norm_intCast_eq_one {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) : ‖(c : ℂ_[p])‖ = 1 := by
  rw [show (c : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (c : ℚ_[p]) by simp, norm_algebraMap']
  refine le_antisymm (Padic.norm_int_le_one c) (not_lt.mp fun h => hc ?_)
  have h' : ‖((c : ℤ_[p]) : ℚ_[p])‖ < 1 := by rwa [PadicInt.coe_intCast]
  exact (PadicInt.norm_int_lt_one_iff_dvd c).mp (by rwa [PadicInt.norm_def])

lemma norm_intCast_le_p {c : ℤ} (hc : (p : ℤ) ∣ c) : ‖(c : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
  obtain ⟨d, rfl⟩ := hc
  push_cast
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le d)

lemma key_div (N : ℕ) (hN : 1 ≤ N) (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ (p ^ N)) (Q : ℤ[X])
    (hQ : ‖aeval ζ Q‖ ≤ ‖(p : ℂ_[p])‖) :
    cyclotomic (p ^ N) (ZMod p) ∣ Q.map (Int.castRingHom (ZMod p)) := by
  have hp := hpf.out
  set Φ := cyclotomic (p ^ N) ℤ
  have hΦm : Φ.Monic := cyclotomic.monic _ _
  set R := Q %ₘ Φ
  have hQR : Q = R + Φ * (Q /ₘ Φ) := (modByMonic_add_div Q Φ).symm
  have hζΦ : aeval ζ Φ = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (IsPrimitiveRoot.isRoot_cyclotomic (pow_pos hp.pos N) hζ)
  have hRζ : aeval ζ R = aeval ζ Q := by
    conv_rhs => rw [hQR]
    rw [map_add, map_mul, hζΦ, zero_mul, add_zero]
  -- all coefficients of `R` are divisible by `p`
  suffices hR : R.map (Int.castRingHom (ZMod p)) = 0 by
    rw [hQR, Polynomial.map_add, hR, zero_add, Polynomial.map_mul, map_cyclotomic]
    exact dvd_mul_right _ _
  set T := taylor 1 R
  suffices hT : T.map (Int.castRingHom (ZMod p)) = 0 by
    have : R = taylor (-1) T := by simp [T, taylor_taylor]
    rw [this, map_taylor, hT]; simp
  -- otherwise, look at the first coefficient of `T` prime to `p`
  by_contra hne
  have hex : ∃ i, ¬ (p : ℤ) ∣ T.coeff i := by
    by_contra h
    push Not at h
    apply hne
    ext i
    simp only [coeff_map, eq_intCast, coeff_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h i
  set i₀ := Nat.find hex
  have hi₀ : ¬ (p : ℤ) ∣ T.coeff i₀ := Nat.find_spec hex
  have hlt : ∀ i < i₀, (p : ℤ) ∣ T.coeff i := fun i hi => by
    simpa using Nat.find_min hex hi
  -- degrees
  have hφpos : 0 < (p ^ N).totient := Nat.totient_pos.mpr (pow_pos hp.pos _)
  have hRdeg : R.natDegree < (p ^ N).totient := by
    have hdeg : Φ.natDegree = (p ^ N).totient := natDegree_cyclotomic _ _
    rcases eq_or_ne R 0 with h | h
    · rw [h, natDegree_zero]; exact hφpos
    · exact (natDegree_modByMonic_lt Q hΦm (by
        intro h1; rw [h1, natDegree_one] at hdeg; omega)).trans_eq hdeg
  have hi₀deg : i₀ < (p ^ N).totient := by
    by_contra hge
    push Not at hge
    apply hi₀
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)]
    exact dvd_zero _
  -- norms
  set π := ζ - 1
  set ρ := ‖π‖
  have hρφ : ρ ^ (p ^ N).totient = ‖(p : ℂ_[p])‖ := by
    have : NeZero (p ^ N) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have h := hζ.norm_sub_one_pow_totient
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rwa [eval_one_cyclotomic_prime_pow] at h
  have hρ1 : ρ < 1 := EvalAux.norm_sub_one_lt hN hζ
  have hρ0 : 0 < ρ := by
    have hpn : (0 : ℝ) < ‖(p : ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast hp.ne_zero)
    rw [← hρφ] at hpn
    by_contra h
    have h0 : ρ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [h0, zero_pow hφpos.ne'] at hpn
    exact lt_irrefl _ hpn
  -- evaluation as a sum
  have heval : aeval ζ R = ∑ i ∈ Finset.range (T.natDegree + 1), (T.coeff i : ℂ_[p]) * π ^ i := by
    have hT : (taylor 1 R).map (algebraMap ℤ ℂ_[p]) = taylor 1 (R.map (algebraMap ℤ ℂ_[p])) := by
      rw [map_taylor, map_one]
    rw [aeval_def, eval₂_eq_eval_map, show ζ = π + 1 by simp [π], ← taylor_eval, ← hT,
      eval_eq_sum_range' (n := T.natDegree + 1)]
    · refine Finset.sum_congr (by simp [T]) fun x _ => ?_
      rw [coeff_map, eq_intCast]
    · exact lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _)
  have hmem : i₀ ∈ Finset.range (T.natDegree + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact le_natDegree_of_ne_zero fun h => hi₀ (by rw [h]; exact dvd_zero _)
  rw [← Finset.add_sum_erase _ _ hmem] at heval
  set C := max (ρ ^ (p ^ N).totient) (ρ ^ (i₀ + 1))
  have hC : C < ρ ^ i₀ := max_lt (pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 hi₀deg)
    (pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 (Nat.lt_succ_self _))
  have hrest : ‖∑ i ∈ (Finset.range (T.natDegree + 1)).erase i₀, (T.coeff i : ℂ_[p]) * π ^ i‖ ≤ C := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [Finset.mem_erase] at hi
    rw [norm_mul, norm_pow]
    rcases lt_or_gt_of_ne hi.1 with h | h
    · calc ‖(T.coeff i : ℂ_[p])‖ * ρ ^ i ≤ ‖(p : ℂ_[p])‖ * 1 :=
            mul_le_mul (norm_intCast_le_p (hlt i h)) (pow_le_one₀ hρ0.le hρ1.le) (by positivity)
              (norm_nonneg _)
        _ = ρ ^ (p ^ N).totient := by rw [mul_one, hρφ]
        _ ≤ C := le_max_left _ _
    · calc ‖(T.coeff i : ℂ_[p])‖ * ρ ^ i ≤ 1 * ρ ^ (i₀ + 1) :=
            mul_le_mul (norm_intCast_le _) (pow_le_pow_of_le_one hρ0.le hρ1.le h) (by positivity)
              zero_le_one
        _ ≤ C := by rw [one_mul]; exact le_max_right _ _
  have hfirst : ‖(T.coeff i₀ : ℂ_[p]) * π ^ i₀‖ = ρ ^ i₀ := by
    rw [norm_mul, norm_pow, norm_intCast_eq_one hi₀, one_mul]
  have hnorm : ‖aeval ζ R‖ = ρ ^ i₀ := by
    rw [heval, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
      rw [hfirst]; exact (lt_of_le_of_lt hrest hC).ne'), hfirst]
    exact max_eq_left (le_trans hrest hC.le)
  rw [hRζ] at hnorm
  rw [hnorm, ← hρφ] at hQ
  have := (pow_le_pow_iff_right_of_lt_one₀ hρ0 hρ1).mp hQ
  omega

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {M : ℕ} [NeZero M] {F : HeckeRing.GL2.Newform M 2}

lemma modSymRat_spec {D : ℕ} (hD : 0 < D) (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n)
    (x : ℚ) : ∃ n : ℤ, modSymRat E F x = n / D ∧ ((modSymRat E F x : ℚ) : ℝ) = modSym E F x := by
  obtain ⟨n, hn⟩ := hDint x
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hr : ((n / D : ℚ) : ℝ) = modSym E F x := by
    push_cast; field_simp; linarith
  have hex : ∃ r : ℚ, (r : ℝ) = modSym E F x := ⟨_, hr⟩
  have hc : modSymRat E F x = hex.choose := by simp [modSymRat, hex]
  have h1 : modSymRat E F x = n / D := by
    rw [hc]; exact_mod_cast hex.choose_spec.trans hr.symm
  exact ⟨n, h1, by rw [hc]; exact hex.choose_spec⟩

lemma S_eq_Ssym {D : ℕ} (hD : 0 < D) (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n)
    (p j : ℕ) [Fact p.Prime] (a : (ZMod (p ^ j))ˣ) :
    S E F p j a = ((Ssym (modSymRat E F) p j a : ℚ) : ℝ) := by
  unfold S Ssym
  push_cast
  exact Finset.sum_congr rfl fun η _ => by obtain ⟨_, _, h⟩ := modSymRat_spec hD hDint (E := E) (F := F) ((((η * a : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)).val : ℚ) / (p ^ j : ℚ)); exact_mod_cast h.symm

lemma Ssym_int {D : ℕ} (hD : 0 < D) (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n)
    (p j : ℕ) [Fact p.Prime] (a : (ZMod (p ^ j))ˣ) :
    ∃ n : ℤ, (D : ℚ) * Ssym (modSymRat E F) p j a = n := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  choose n hn using fun x => modSymRat_spec (E := E) (F := F) hD hDint x
  refine ⟨∑ η ∈ (Delta p j : Set (ZMod (p ^ j))ˣ).toFinset,
    n ((((η * a : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)).val : ℚ) / (p ^ j : ℚ)), ?_⟩
  unfold Ssym
  rw [Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [(hn _).1]; field_simp

lemma Ssym_mul_Delta (sym : ℚ → ℚ) (p j : ℕ) [Fact p.Prime] (a η : (ZMod (p ^ j))ˣ)
    (hη : η ∈ Delta p j) : Ssym sym p j (η * a) = Ssym sym p j a := by
  unfold Ssym
  refine Finset.sum_nbij' (fun x => x * η) (fun x => x * η⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [Set.mem_toFinset, SetLike.mem_coe] at hx ⊢; exact mul_mem hx hη
  · intro x hx; simp only [Set.mem_toFinset, SetLike.mem_coe] at hx ⊢
    exact mul_mem hx (inv_mem hη)
  · intro x _; simp
  · intro x _; simp
  · intro x _; simp only [mul_assoc]

/-- the image of `γ` modulo `p^j` -/
noncomputable abbrev gq (p : ℕ) [Fact p.Prime] (γ : ℤ_[p]ˣ) (j : ℕ) : (ZMod (p ^ j))ˣ :=
  Units.map (PadicInt.toZModPow j).toMonoidHom γ

lemma red_gq (p : ℕ) [Fact p.Prime] (γ : ℤ_[p]ˣ) (j : ℕ) : redUnits p j (gq p γ j) = gq p γ (j - 1) := by
  ext
  simp only [redUnits, ZMod.unitsMap_val, Units.coe_map]
  exact RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (j - 1) j (Nat.sub_le j 1)) _

lemma orderOf_mk_gq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (γ : ℤ_[p]ˣ) (hγ : IsTopGenerator p γ)
    (j : ℕ) (hj : 2 ≤ j) :
    orderOf (QuotientGroup.mk (s := Delta p j) (gq p γ j)) = p ^ (j - 1) := by
  obtain ⟨hc, ht⟩ := generator_generates_quotient p hp γ hγ j hj
  rw [← hc, ← Nat.card_zpowers, ht, Subgroup.card_top]

lemma exists_exp (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (γ : ℤ_[p]ˣ) (hγ : IsTopGenerator p γ)
    (j : ℕ) (hj : 2 ≤ j) (a : (ZMod (p ^ j))ˣ) :
    ∃ k < p ^ (j - 1), ∃ η ∈ Delta p j, a = η * gq p γ j ^ k := by
  obtain ⟨-, ht⟩ := generator_generates_quotient p hp γ hγ j hj
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
    (ht ▸ Subgroup.mem_top (QuotientGroup.mk (s := Delta p j) a))
  have hord := orderOf_mk_gq p hp γ hγ j hj
  have hpos : (0 : ℤ) < (p ^ (j - 1) : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos _
  set k := (m % ((p ^ (j - 1) : ℕ) : ℤ)).toNat
  have hk : (k : ℤ) = m % ((p ^ (j - 1) : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  refine ⟨k, by have := Int.emod_lt_of_pos m hpos; omega, (gq p γ j ^ k)⁻¹ * a, ?_,
    by rw [mul_comm ((gq p γ j ^ k)⁻¹) a, mul_assoc, inv_mul_cancel, mul_one]⟩
  have : (QuotientGroup.mk (s := Delta p j) (gq p γ j)) ^ k = QuotientGroup.mk a := by
    rw [← hm, ← zpow_natCast, hk, ← hord, zpow_mod_orderOf]
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq] at this
  exact this

lemma exp_congr (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (γ : ℤ_[p]ˣ) (hγ : IsTopGenerator p γ)
    (j : ℕ) (hj : 2 ≤ j) (k k' : ℕ) (η η' : (ZMod (p ^ j))ˣ) (hη : η ∈ Delta p j)
    (hη' : η' ∈ Delta p j)
    (h : redUnits p j (η * gq p γ j ^ k) = redUnits p j (η' * gq p γ j ^ k')) :
    k % p ^ (j - 2) = k' % p ^ (j - 2) := by
  rcases eq_or_lt_of_le hj with rfl | hj3
  · simp [Nat.mod_one]
  have hbij := delta_reduction_bijective p (j - 1) j (by omega) (Nat.sub_le j 1)
  have h1 : redUnits p j η ∈ Delta p (j - 1) := hbij.mapsTo hη
  have h1' : redUnits p j η' ∈ Delta p (j - 1) := hbij.mapsTo hη'
  rw [map_mul, map_mul, map_pow, map_pow, red_gq] at h
  have hord := orderOf_mk_gq p hp γ hγ (j - 1) (by omega)
  rw [show j - 1 - 1 = j - 2 by omega] at hord
  have : (QuotientGroup.mk (s := Delta p (j - 1)) (gq p γ (j - 1))) ^ k =
      (QuotientGroup.mk (s := Delta p (j - 1)) (gq p γ (j - 1))) ^ k' := by
    rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, QuotientGroup.eq]
    have h2 : gq p γ (j - 1) ^ k' = ((redUnits p j η')⁻¹ * redUnits p j η) * gq p γ (j - 1) ^ k := by
      rw [mul_assoc, h, inv_mul_cancel_left]
    have e : (gq p γ (j - 1) ^ k)⁻¹ * gq p γ (j - 1) ^ k' =
        ((redUnits p j η')⁻¹ * redUnits p j η) := by
      rw [h2, mul_comm _ (gq p γ (j - 1) ^ k), inv_mul_cancel_left]
    rw [e]
    exact mul_mem (inv_mem h1') h1
  set X := (QuotientGroup.mk (s := Delta p (j - 1)) (gq p γ (j - 1)))
  have hpos : 0 < orderOf X := by rw [hord]; exact pow_pos (Fact.out : p.Prime).pos _
  rw [← hord]
  exact pow_injOn_Iio_orderOf (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)
    (by simp only [pow_mod_orderOf]; exact this)

lemma gap_core {D : ℕ} (hD : 0 < D) (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n)
    (p : ℕ) [hpf : Fact p.Prime] (hp : p ≠ 2) (γ : ℤ_[p]ˣ) (hγ : IsTopGenerator p γ)
    (j : ℕ) (hj : 2 ≤ j)
    (hbound : ∀ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ (j - 1)) →
      ‖aeval ζ (genPoly (modSymRat E F) p γ j)‖ ≤ ‖(p : ℂ_[p])‖) :
    GapProperty E F D p j := by
  choose n hn using fun k : ℕ => Ssym_int (E := E) (F := F) hD hDint p j (gq p γ j ^ k)
  set Qz : ℤ[X] := ∑ k ∈ Finset.range (p ^ (j - 1)), monomial k (n k)
  have hcoeff : ∀ k < p ^ (j - 1), Qz.coeff k = n k := by
    intro k hk
    rw [finsetSum_coeff, Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [coeff_monomial, hb]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  have hdeg : Qz.natDegree < p ^ (j - 1) := by
    have hpos : 0 < p ^ (j - 1) := pow_pos hpf.out.pos _
    have : Qz.natDegree ≤ p ^ (j - 1) - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro k hk
      exact (natDegree_monomial_le _).trans (by rw [Finset.mem_range] at hk; omega)
    omega
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have haeval : ∀ ζ : ℂ_[p], aeval ζ Qz = (D : ℂ_[p]) * aeval ζ (genPoly (modSymRat E F) p γ j) := by
    intro ζ
    simp only [Qz, genPoly, map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]; congr 1
    have := congrArg (algebraMap ℚ ℂ_[p]) (hn k)
    simp only [map_mul, map_natCast, map_intCast] at this
    simp [← this]
    left; rfl
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ (j - 1)) := by
    have : NeZero (p ^ (j - 1)) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
    exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _
  have hdiv := key_div (j - 1) (by omega) ζ hζ Qz (by
    rw [haeval, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast norm_intCast_le (D : ℤ))).trans
      (hbound ζ hζ))
  have hper := coeff_periodic (j - 1) (by omega) _ (lt_of_le_of_lt natDegree_map_le hdeg) hdiv
  intro a a' haa
  obtain ⟨k, hk, η, hη, rfl⟩ := exists_exp p hp γ hγ j hj a
  obtain ⟨k', hk', η', hη', rfl⟩ := exists_exp p hp γ hγ j hj a'
  have hcong := exp_congr p hp γ hγ j hj k k' η η' hη hη' haa
  rw [show j - 2 = j - 1 - 1 by omega] at hcong
  have hz : ((n k : ℤ) : ZMod p) = ((n k' : ℤ) : ZMod p) := by
    have hzz : (Qz.map (Int.castRingHom (ZMod p))).coeff k =
        (Qz.map (Int.castRingHom (ZMod p))).coeff k' := by
      rw [hper k hk, hper k' hk', hcong]
    rw [coeff_map, coeff_map, hcoeff k hk, hcoeff k' hk'] at hzz
    simpa using hzz
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz
  refine ⟨-t, ?_⟩
  rw [S_eq_Ssym hD hDint, S_eq_Ssym hD hDint, Ssym_mul_Delta _ _ _ _ _ hη,
    Ssym_mul_Delta _ _ _ _ _ hη']
  have e := congrArg (fun x : ℚ => (x : ℝ)) ((hn k).trans (congrArg _ rfl))
  have e' := congrArg (fun x : ℚ => (x : ℝ)) (hn k')
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at e e'
  rw [mul_sub, e, e']
  have : ((n k' - n k : ℤ) : ℝ) = (p * t : ℤ) := by exact_mod_cast ht
  push_cast at this ⊢
  linarith

lemma norm_evalDisc_le (L : PowerSeries ℤ_[p]) (hL : ∀ n, ¬ IsUnit (PowerSeries.coeff n L))
    {z : ℂ_[p]} (hz : ‖z‖ < 1) : ‖evalDisc p L z‖ ≤ ‖(p : ℂ_[p])‖ := by
  rw [EvalAux.evalDisc_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro n
  rw [norm_mul, norm_pow, EvalAux.norm_ι]
  obtain ⟨d, hd⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp (hL n))
  have hpn : ‖(p : ℂ_[p])‖ = ‖(p : ℤ_[p])‖ := by
    rw [← EvalAux.norm_ι, map_natCast]
  rw [hd, norm_mul, hpn]
  calc ‖(p : ℤ_[p])‖ * ‖d‖ * ‖z‖ ^ n ≤ ‖(p : ℤ_[p])‖ * 1 * 1 := by
        gcongr
        · exact PadicInt.norm_le_one d
        · exact pow_le_one₀ (norm_nonneg _) hz.le
    _ = _ := by ring

lemma norm_aeval_int_le (Q : ℤ[X]) {ζ : ℂ_[p]} (hζ : ‖ζ‖ ≤ 1) : ‖aeval ζ Q‖ ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [zsmul_eq_mul, norm_mul, norm_pow]
  exact mul_le_one₀ (norm_intCast_le _) (by positivity) (pow_le_one₀ (norm_nonneg _) hζ)

lemma norm_root_eq_one {N : ℕ} (hN : 0 < N) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ N) : ‖ζ‖ = 1 := by
  have h := congrArg norm hζ.pow_eq_one
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp h

end GapAux

open GapAux in
/-- §1, (gap), ordinary case: if `μ(L_p(E)) ≠ 0` then `p ∣ D(S(a) - S(a'))` on fibers modulo
`q/p`, for every `j ≥ 2`. -/
theorem gap_of_ordinary (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (D : ℕ) (hD : 0 < D)
    (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n)
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hgood : IsGoodPrime E p) (hord : ¬ (p : ℤ) ∣ ap E p)
    (γ : ℤ_[p]ˣ) (hγ : IsTopGenerator p γ)
    (hex : ∃ L, IsOrdinaryInterpolant (modSymRat E F) p (ap E p) γ L)
    (hmu : ¬ MuVanishes p (ordinaryPAdicL E F p γ)) (j : ℕ) (hj : 2 ≤ j) :
    GapProperty E F D p j := by
  have hL : ordinaryPAdicL E F p γ = hex.choose := by simp [ordinaryPAdicL, hex]
  have hspec := hex.choose_spec
  rw [hL] at hmu
  have hmu' : ∀ n, ¬ IsUnit (PowerSeries.coeff n hex.choose) := fun n h => hmu ⟨n, h⟩
  refine gap_core hD hDint p (by omega) γ hγ j hj fun ζ hζ => ?_
  rw [hspec j hj ζ hζ, norm_mul, norm_pow]
  have hz := EvalAux.norm_sub_one_lt (by omega) hζ
  have hα : ‖algebraMap ℚ_[p] ℂ_[p] ((unitRoot p (ap E p) : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := by
    rw [← EvalAux.ι_apply, EvalAux.norm_ι]; exact PadicInt.norm_le_one _
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hα)).trans
    (norm_evalDisc_le _ hmu' hz)

open GapAux in
/-- §1, (gap), signed case: if `μ(L_p^±(E)) ≠ 0` then (gap) holds for every `j ≥ 2` of the
corresponding parity (`e = 0`: even, `e = 1`: odd). -/
theorem gap_of_signed (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (D : ℕ) (hD : 0 < D)
    (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n)
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hgood : IsGoodPrime E p) (hss : ap E p = 0)
    (e : ℕ) (he : e < 2) (γ : ℤ_[p]ˣ) (hγ : IsTopGenerator p γ)
    (hex : ∃ L, IsSignedInterpolant (modSymRat E F) p e γ L)
    (hmu : ¬ MuVanishes p (signedPAdicL E F p e γ)) (j : ℕ) (hj : 2 ≤ j) (hje : j % 2 = e) :
    GapProperty E F D p j := by
  have hL : signedPAdicL E F p e γ = hex.choose := by simp [signedPAdicL, hex]
  have hspec := hex.choose_spec
  rw [hL] at hmu
  have hmu' : ∀ n, ¬ IsUnit (PowerSeries.coeff n hex.choose) := fun n h => hmu ⟨n, h⟩
  refine gap_core hD hDint p (by omega) γ hγ j hj fun ζ hζ => ?_
  rw [hspec j hj hje ζ hζ, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hz := EvalAux.norm_sub_one_lt (by omega) hζ
  have hζ1 := norm_root_eq_one (pow_pos (Fact.out : p.Prime).pos _) hζ
  have hprod : ‖∏ i ∈ (Finset.Ico 1 (j - 1)).filter (fun i => i % 2 = j % 2),
      aeval ζ (cyclotomic (p ^ i) ℚ)‖ ≤ 1 := by
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i _
    have : aeval ζ (cyclotomic (p ^ i) ℚ) = aeval ζ (cyclotomic (p ^ i) ℤ) := by
      rw [aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, map_cyclotomic,
        map_cyclotomic]
    rw [this]
    exact norm_aeval_int_le _ hζ1.le
  exact (mul_le_of_le_one_left (norm_nonneg _) hprod).trans (norm_evalDisc_le _ hmu' hz)

section SpacingAux
open Finset
variable {α β : Type*} [Fintype α] [DecidableEq β] (r : α → β) (x : α → ℝ)

/-- fiber of `a` -/
abbrev fib (a : α) : Finset α := univ.filter (fun b => r b = r a)

lemma fib_eq {a b : α} (h : r b = r a) : fib r b = fib r a := by
  ext c; simp [h]

lemma card_fib_pos (a : α) : (0 : ℝ) < (fib r a).card := by
  exact_mod_cast card_pos.mpr ⟨a, by simp⟩

/-- mean over the fiber -/
noncomputable abbrev fmean (a : α) : ℝ := (∑ b ∈ fib r a, x b) / (fib r a).card

lemma sum_sub_fmean (a : α) : ∑ b ∈ fib r a, (x b - fmean r x a) = 0 := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, fmean]
  field_simp [(card_fib_pos r a).ne']
  ring

lemma sub_fmean_eq (a : α) :
    x a - fmean r x a = (∑ b ∈ fib r a, (x a - x b)) / (fib r a).card := by
  have h := card_fib_pos r a
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, fmean]
  field_simp

lemma sum_mean_sq (a : α) :
    (∑ b ∈ fib r a, (x a - x b) ^ 2) / (fib r a).card =
      (x a - fmean r x a) ^ 2 + (∑ b ∈ fib r a, (x b - fmean r x a) ^ 2) / (fib r a).card := by
  have h := card_fib_pos r a
  have e : ∀ b, (x a - x b) ^ 2 = (x a - fmean r x a) ^ 2 + (x b - fmean r x a) ^ 2 -
      2 * (x a - fmean r x a) * (x b - fmean r x a) := fun b => by ring
  simp_rw [e, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    sum_sub_fmean, mul_zero, sub_zero]
  field_simp

lemma sum_fib_swap (g : α → ℝ) :
    ∑ a, (∑ b ∈ fib r a, g b) / (fib r a).card = ∑ b, g b := by
  have : ∀ a, (∑ b ∈ fib r a, g b) / (fib r a).card = ∑ b ∈ fib r a, g b / (fib r b).card := by
    intro a
    rw [sum_div]
    refine sum_congr rfl fun b hb => ?_
    rw [fib_eq r (a := a) (b := b) (by simpa using hb)]
  simp_rw [this, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter]
  have e : univ.filter (fun a => r b = r a) = fib r b := by ext c; simp [eq_comm]
  rw [e, sum_const, nsmul_eq_mul]
  have h := card_fib_pos r b
  field_simp

lemma fmean_eq {a b : α} (h : r b = r a) : fmean r x b = fmean r x a := by
  simp only [fmean, fib_eq r h]

lemma fiber_spacing (c : ℝ) (hc : 0 ≤ c)
    (hx : ∀ a b, r b = r a → |x a - x b| ≤ c * (x a - x b) ^ 2) :
    ∑ a, |x a - fmean r x a| ≤ 2 * c * ∑ a, (x a - fmean r x a) ^ 2 := by
  have step : ∀ a, |x a - fmean r x a| ≤
      c * ((x a - fmean r x a) ^ 2 + (∑ b ∈ fib r a, (x b - fmean r x b) ^ 2) / (fib r a).card) := by
    intro a
    have h := card_fib_pos r a
    have e2 : ∑ b ∈ fib r a, (x b - fmean r x b) ^ 2 = ∑ b ∈ fib r a, (x b - fmean r x a) ^ 2 :=
      sum_congr rfl fun b hb => by rw [fmean_eq r x (by simpa using hb)]
    rw [e2, ← sum_mean_sq, sub_fmean_eq, abs_div, abs_of_pos h, mul_div_assoc', mul_sum]
    gcongr
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => hx a b (by simpa using hb))
  calc ∑ a, |x a - fmean r x a|
      ≤ ∑ a, c * ((x a - fmean r x a) ^ 2 +
          (∑ b ∈ fib r a, (x b - fmean r x b) ^ 2) / (fib r a).card) := sum_le_sum fun a _ => step a
    _ = 2 * c * ∑ a, (x a - fmean r x a) ^ 2 := by
      rw [← mul_sum, sum_add_distrib, sum_fib_swap]; ring

end SpacingAux


/-- §1, (spacing): under (gap), `‖S°‖₁ ≤ (2D/p) ‖S°‖₂²` (normalized norms over `G`). -/
theorem spacing (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (D : ℕ) (hD : 0 < D) (p : ℕ) [Fact p.Prime] (j : ℕ) (hj : 2 ≤ j)
    (hgap : GapProperty E F D p j) :
    avgG p j (fun a => |Scirc E F p j a|) ≤
      2 * D / p * avgG p j (fun a => Scirc E F p j a ^ 2) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have key := fiber_spacing (redUnits p j) (S E F p j) (D / p) (by positivity) (by
    intro a b hab
    obtain ⟨n, hn⟩ := hgap a b hab.symm
    set d := S E F p j a - S E F p j b
    rcases eq_or_ne n 0 with rfl | hn0
    · have : d = 0 := by simpa [hD'.ne'] using hn
      simp [this]
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
      have h' := congrArg abs hn
      rw [abs_mul, abs_mul, abs_of_pos hD', abs_of_pos hp] at h'
      have hdge : (p : ℝ) ≤ D * |d| := by rw [h']; nlinarith
      rw [← sq_abs d, div_mul_eq_mul_div, le_div_iff₀ hp]
      have := abs_nonneg d
      nlinarith)
  unfold avgG Scirc
  have hc : (0 : ℝ) < Fintype.card (ZMod (p ^ j))ˣ := by exact_mod_cast Fintype.card_pos
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hc]
  convert key using 2
  ring

namespace FourierAux

/-- characters trivial on a subgroup -/
noncomputable def Tr {n : ℕ} [NeZero n] (H : Subgroup (ZMod n)ˣ) : Finset (DirichletCharacter ℂ n) :=
  (Set.toFinite {χ : DirichletCharacter ℂ n | ∀ h ∈ H, χ (h : ZMod n) = 1}).toFinset

lemma mem_Tr {n : ℕ} [NeZero n] {H : Subgroup (ZMod n)ˣ} {χ : DirichletCharacter ℂ n} :
    χ ∈ Tr H ↔ ∀ h ∈ H, χ (h : ZMod n) = 1 := by simp [Tr]

lemma card_Tr {n : ℕ} [NeZero n] (H : Subgroup (ZMod n)ˣ) : (Tr H).card = H.index := by
  rw [← XAux.card_trivialOn n H, Tr, ← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
  rfl

/-- orthogonality for characters trivial on `H` -/
lemma sum_Tr {n : ℕ} [NeZero n] (H : Subgroup (ZMod n)ˣ) (u : (ZMod n)ˣ) :
    ∑ χ ∈ Tr H, χ (u : ZMod n) = if u ∈ H then ((Tr H).card : ℂ) else 0 := by
  split_ifs with hu
  · rw [Finset.sum_congr rfl fun χ hχ => mem_Tr.mp hχ u hu]; simp
  · -- a character trivial on `H` but not at `u`
    have hex : ∃ φ : (ZMod n)ˣ →* ℂˣ, (∀ y ∈ H, φ y = 1) ∧ φ u ≠ 1 := by
      by_contra h
      push Not at h
      exact hu ((CommGroup.forall_monoidHom_apply_eq_one_iff (M := ℂ) H u).mp fun φ hφ => h φ hφ)
    obtain ⟨φ, hφH, hφu⟩ := hex
    set χ₀ : DirichletCharacter ℂ n := MulChar.ofUnitHom φ
    have hχ₀ : ∀ y : (ZMod n)ˣ, χ₀ y = φ y := fun y => MulChar.ofUnitHom_coe φ y
    have hmem : χ₀ ∈ Tr H := mem_Tr.mpr fun h hh => by rw [hχ₀, hφH h hh, Units.val_one]
    have hperm : ∑ χ ∈ Tr H, χ (u : ZMod n) = ∑ χ ∈ Tr H, (χ₀ * χ) (u : ZMod n) := by
      refine Finset.sum_nbij' (fun χ => χ₀⁻¹ * χ) (fun χ => χ₀ * χ) ?_ ?_ ?_ ?_ ?_
      · intro χ hχ
        simp only [mem_Tr] at hχ ⊢
        intro h hh
        rw [MulChar.mul_apply, hχ h hh, MulChar.inv_apply_eq_inv', mem_Tr.mp hmem h hh]; simp
      · intro χ hχ
        simp only [mem_Tr] at hχ ⊢
        intro h hh
        rw [MulChar.mul_apply, hχ h hh, mem_Tr.mp hmem h hh, one_mul]
      · intro χ _; simp [← mul_assoc]
      · intro χ _; simp [← mul_assoc]
      · intro χ _; simp [← mul_assoc]
    have hfac : ∑ χ ∈ Tr H, (χ₀ * χ) (u : ZMod n) = χ₀ u * ∑ χ ∈ Tr H, χ (u : ZMod n) := by
      rw [Finset.mul_sum]; rfl
    rw [hfac] at hperm
    have hne : (χ₀ u : ℂ) ≠ 1 := by
      rw [hχ₀]; intro h; exact hφu (Units.ext h)
    have : (1 - χ₀ u) * ∑ χ ∈ Tr H, χ (u : ZMod n) = 0 := by rw [sub_mul, one_mul, ← hperm, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne.symm)

variable {p : ℕ} [hpf : Fact p.Prime]

/-- the preimage of `Δ` modulo `q/p` -/
noncomputable abbrev Hj (p j : ℕ) : Subgroup (ZMod (p ^ j))ˣ := (Delta p (j - 1)).comap (redUnits p j)

lemma mem_Xchars_iff (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) (χ : DirichletCharacter ℂ (p ^ j)) :
    χ ∈ Xchars p j ↔ χ ∈ Tr (Delta p j) ∧ χ ∉ Tr (Hj p j) := by
  have hbij := delta_reduction_bijective p (j - 1) j (by omega) (Nat.sub_le j 1)
  have htrivH : (χ ∈ Tr (Hj p j)) ↔ (χ ∈ Tr (Delta p j) ∧ χ.FactorsThrough (p ^ (j - 1))) := by
    rw [mem_Tr, mem_Tr,
      DirichletCharacter.factorsThrough_iff_ker_unitsMap (pow_dvd_pow p (Nat.sub_le j 1))]
    constructor
    · intro h
      refine ⟨fun η hη => h η (hbij.mapsTo hη), fun κ hκ => ?_⟩
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
      apply h
      show redUnits p j κ ∈ Delta p (j - 1)
      rw [show redUnits p j κ = 1 from hκ]; exact one_mem _
    · rintro ⟨h1, h2⟩ a ha
      obtain ⟨η, hη, hηa⟩ := hbij.surjOn ha
      have hκ : η⁻¹ * a ∈ (ZMod.unitsMap (pow_dvd_pow p (Nat.sub_le j 1))).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv]
        change (ZMod.unitsMap _ η)⁻¹ * redUnits p j a = 1
        rw [hηa]; exact inv_mul_cancel _
      have h3 := h2 hκ
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at h3
      have : a = η * (η⁻¹ * a) := by group
      rw [this, Units.val_mul, map_mul, h1 η hη, h3, one_mul]
  rw [htrivH]
  have : χ ∈ Xchars p j ↔ χ.IsPrimitive ∧ χ ∈ Tr (Delta p j) := by
    simp [Xchars, mem_Tr]
  rw [this, ← XAux.not_primitive_iff j (by omega) χ]
  tauto

lemma Tr_Hj_subset (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) : Tr (Hj p j) ⊆ Tr (Delta p j) := by
  have hbij := delta_reduction_bijective p (j - 1) j (by omega) (Nat.sub_le j 1)
  intro χ hχ
  rw [mem_Tr] at hχ ⊢
  exact fun η hη => hχ η (hbij.mapsTo hη)

lemma Xchars_eq (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) :
    Xchars p j = Tr (Delta p j) \ Tr (Hj p j) := by
  ext χ; rw [mem_Xchars_iff hp j hj, Finset.mem_sdiff]

lemma sum_Xchars (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) (u : (ZMod (p ^ j))ˣ) :
    ∑ χ ∈ Xchars p j, χ (u : ZMod (p ^ j)) =
      (if u ∈ Delta p j then ((p : ℂ) ^ (j - 1)) else 0) -
        (if u ∈ Hj p j then ((p : ℂ) ^ (j - 2)) else 0) := by
  rw [Xchars_eq hp j hj, Finset.sum_sdiff_eq_sub (Tr_Hj_subset hp j hj), sum_Tr, sum_Tr,
    card_Tr, card_Tr, XAux.index_Delta j (by omega)]
  have hH : (Hj p j).index = p ^ (j - 2) := by
    rw [Hj, Subgroup.index_comap_of_surjective _ (f := redUnits p j) (ZMod.unitsMap_surjective _),
      XAux.index_Delta (j - 1) (by omega), show j - 1 - 1 = j - 2 by omega]
  rw [hH]
  push_cast; rfl

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {M : ℕ} [NeZero M] {F : HeckeRing.GL2.Newform M 2}

lemma S_mul_Delta (j : ℕ) (a η : (ZMod (p ^ j))ˣ) (hη : η ∈ Delta p j) :
    S E F p j (η * a) = S E F p j a := by
  unfold S
  refine Finset.sum_nbij' (fun x => x * η) (fun x => x * η⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [Set.mem_toFinset, SetLike.mem_coe] at hx ⊢; exact mul_mem hx hη
  · intro x hx; simp only [Set.mem_toFinset, SetLike.mem_coe] at hx ⊢
    exact mul_mem hx (inv_mem hη)
  · intro x _; simp
  · intro x _; simp
  · intro x _; simp only [mul_assoc]

lemma card_fiber (j : ℕ) (hj : 2 ≤ j) (a : (ZMod (p ^ j))ˣ) :
    (Finset.univ.filter (fun b => redUnits p j b = redUnits p j a)).card = p := by
  trans Nat.card (redUnits p j).ker
  swap; · exact XAux.card_ker_red j hj
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun b => ⟨a⁻¹ * b, by rw [MonoidHom.mem_ker, map_mul, map_inv, b.2, inv_mul_cancel]⟩
      invFun := fun κ => ⟨a * κ, by
        have := κ.2; rw [MonoidHom.mem_ker] at this; rw [map_mul, this, mul_one]⟩
      left_inv := fun b => by ext; simp
      right_inv := fun κ => by ext; simp }

lemma card_Delta_finset (j : ℕ) (hj : 1 ≤ j) :
    ((Delta p j : Set (ZMod (p ^ j))ˣ).toFinset.card : ℂ) = (p : ℂ) - 1 := by
  have h := card_Delta p j hj (delta_reduction_bijective p 1 j le_rfl hj)
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
  rw [show Nat.card (Delta p j : Set (ZMod (p ^ j))ˣ) = Nat.card (Delta p j) from rfl, h,
    Nat.cast_sub hpf.out.one_le, Nat.cast_one]

lemma sum_filter_Delta (j : ℕ) (hj : 1 ≤ j) (a : (ZMod (p ^ j))ˣ) :
    ∑ b ∈ Finset.univ.filter (fun b => a * b⁻¹ ∈ Delta p j), (S E F p j b : ℂ) =
      ((p : ℂ) - 1) * S E F p j a := by
  rw [← card_Delta_finset j hj, ← nsmul_eq_mul, ← Finset.sum_const]
  symm
  refine Finset.sum_bij (fun η _ => η * a) ?_ ?_ ?_ ?_
  · intro η hη
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have : a * (η * a)⁻¹ = η⁻¹ := by group
    rw [this]; exact inv_mem (by simpa using hη)
  · intro η _ η' _ h; exact mul_right_cancel h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨b * a⁻¹, by simpa using (show b * a⁻¹ = (a * b⁻¹)⁻¹ by group) ▸ inv_mem hb, by group⟩
  · intro η hη
    rw [S_mul_Delta j a η (by simpa using hη)]

lemma sum_filter_Hj (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) (a : (ZMod (p ^ j))ˣ) :
    ∑ b ∈ Finset.univ.filter (fun b => a * b⁻¹ ∈ Hj p j), (S E F p j b : ℂ) =
      ((p : ℂ) - 1) * ∑ b ∈ Finset.univ.filter (fun b => redUnits p j b = redUnits p j a),
        (S E F p j b : ℂ) := by
  have hbij := delta_reduction_bijective p (j - 1) j (by omega) (Nat.sub_le j 1)
  set Fa := Finset.univ.filter (fun b => redUnits p j b = redUnits p j a)
  set Dl := (Delta p j : Set (ZMod (p ^ j))ˣ).toFinset
  rw [← card_Delta_finset j (by omega), ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
  · rintro ⟨η, c⟩ hx
    simp only [Finset.mem_product, Fa, Dl, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_toFinset, SetLike.mem_coe] at hx ⊢
    show redUnits p j (a * (η * c)⁻¹) ∈ Delta p (j - 1)
    rw [map_mul, map_inv, map_mul, hx.2, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    exact inv_mem (hbij.mapsTo hx.1)
  · rintro ⟨η, c⟩ hx ⟨η', c'⟩ hx' h
    simp only [Finset.mem_product, Fa, Dl, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_toFinset, SetLike.mem_coe] at hx hx'
    have hred : redUnits p j η = redUnits p j η' := by
      have := congrArg (redUnits p j) h
      rw [map_mul, map_mul, hx.2, hx'.2] at this
      exact mul_right_cancel this
    have hη : η = η' := hbij.injOn hx.1 hx'.1 hred
    subst hη
    simp only at h
    rw [mul_left_cancel h]
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hb' : redUnits p j (b * a⁻¹) ∈ Delta p (j - 1) := by
      have := inv_mem hb
      rwa [show (a * b⁻¹)⁻¹ = b * a⁻¹ by group] at this
    obtain ⟨η, hη, hηe⟩ := hbij.surjOn hb'
    refine ⟨(η, η⁻¹ * b), ?_, by simp⟩
    simp only [Finset.mem_product, Fa, Dl, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_toFinset, SetLike.mem_coe]
    refine ⟨hη, ?_⟩
    rw [map_mul, map_inv]
    change (redUnits p j η)⁻¹ * _ = _
    rw [show redUnits p j η = redUnits p j (b * a⁻¹) from hηe, map_mul, map_inv]; group
  · rintro ⟨η, c⟩ hx
    simp only [Finset.mem_product, Dl, Set.mem_toFinset, SetLike.mem_coe] at hx
    simp only
    rw [S_mul_Delta j c η hx.1]



theorem fourier_one (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : HeckeRing.GL2.Newform M 2) (hF : E.IsNewformOf F) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) (a : (ZMod (p ^ j))ˣ) :
    (Scirc E F p j a : ℂ) = 1 / ((p : ℂ) ^ (j - 1) * period E) *
      ∑ χ ∈ Xchars p j, χ a * tau χ⁻¹ * twistedL F χ := by
  have hpp := (Fact.out : p.Prime)
  have hΩ : (period E : ℂ) ≠ 0 := by
    exact_mod_cast (WeierstrassCurve.leastPositiveRealPeriod_neronLattice_pos E).ne'
  have hp1 : (p : ℂ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hpp.one_lt.ne'
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hinvX : ∀ χ ∈ Xchars p j, χ⁻¹ ∈ Xchars p j := by
    intro χ hχ
    have h : χ.IsPrimitive ∧ ∀ η ∈ Delta p j, χ (η : ZMod (p ^ j)) = 1 := by simpa [Xchars] using hχ
    have : χ⁻¹.IsPrimitive ∧ ∀ η ∈ Delta p j, χ⁻¹ (η : ZMod (p ^ j)) = 1 :=
      ⟨h.1.inv, fun η hη => by rw [MulChar.inv_apply_eq_inv', h.2 η hη, inv_one]⟩
    simpa [Xchars] using this
  have hb : ∀ χ ∈ Xchars p j, tau χ⁻¹ * twistedL F χ =
      (period E : ℂ) / ((p : ℂ) - 1) * ∑ b : (ZMod (p ^ j))ˣ, (S E F p j b : ℂ) * χ⁻¹ b := by
    intro χ hχ
    have h := birch E F hF p hp j hj χ⁻¹ (hinvX χ hχ)
    rw [inv_inv] at h
    field_simp at h ⊢
    linear_combination (-1 : ℂ) * h
  have hunit : ∀ (χ : DirichletCharacter ℂ (p ^ j)) (b : (ZMod (p ^ j))ˣ),
      χ a * χ⁻¹ b = χ (((a * b⁻¹ : (ZMod (p ^ j))ˣ)) : ZMod (p ^ j)) := by
    intro χ b
    have h1 : χ (b : ZMod (p ^ j)) * χ ((b⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [MulChar.inv_apply_eq_inv', Units.val_mul, map_mul, eq_inv_of_mul_eq_one_right h1]
  -- rewrite the right-hand side
  have hRHS : ∑ χ ∈ Xchars p j, χ a * tau χ⁻¹ * twistedL F χ =
      (period E : ℂ) / ((p : ℂ) - 1) * ∑ b : (ZMod (p ^ j))ˣ, (S E F p j b : ℂ) *
        ((if a * b⁻¹ ∈ Delta p j then ((p : ℂ) ^ (j - 1)) else 0) -
          (if a * b⁻¹ ∈ Hj p j then ((p : ℂ) ^ (j - 2)) else 0)) := by
    simp_rw [mul_assoc, Finset.sum_congr rfl fun χ hχ => congrArg (χ a * ·) (hb χ hχ),
      ← sum_Xchars hp j hj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun χ _ => ?_
    rw [← hunit]; ring
  have hsplit : ∑ b : (ZMod (p ^ j))ˣ, (S E F p j b : ℂ) *
        ((if a * b⁻¹ ∈ Delta p j then ((p : ℂ) ^ (j - 1)) else 0) -
          (if a * b⁻¹ ∈ Hj p j then ((p : ℂ) ^ (j - 2)) else 0)) =
      (p : ℂ) ^ (j - 1) * ∑ b ∈ Finset.univ.filter (fun b => a * b⁻¹ ∈ Delta p j),
          (S E F p j b : ℂ) -
        (p : ℂ) ^ (j - 2) * ∑ b ∈ Finset.univ.filter (fun b => a * b⁻¹ ∈ Hj p j),
          (S E F p j b : ℂ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, ← Finset.sum_mul]
    ring
  rw [hRHS, hsplit, sum_filter_Delta j (by omega), sum_filter_Hj hp j hj]
  unfold Scirc
  push_cast
  rw [card_fiber j hj a]
  have hpj : (p : ℂ) ^ (j - 1) = p * p ^ (j - 2) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpj]
  have hpj2 : (p : ℂ) ^ (j - 2) ≠ 0 := pow_ne_zero _ hp0
  field_simp

lemma sum_units_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (g : ZMod q → ℂ) :
    ∑ b : (ZMod q)ˣ, g b * χ b = ∑ a : ZMod q, g a * χ a := by
  symm
  rw [← Finset.sum_filter_of_ne (p := IsUnit) (fun a _ h => by
    by_contra hu; exact h (by rw [χ.map_nonunit hu, mul_zero]))]
  refine Finset.sum_bij' (fun a ha => IsUnit.unit (Finset.mem_filter.mp ha).2)
    (fun u _ => (u : ZMod q)) (fun a _ => Finset.mem_univ _) (fun u _ => by simp)
    (fun a ha => by simp) (fun u _ => by simp) (fun a ha => by simp)

lemma orth {q : ℕ} [NeZero q] (χ χ' : DirichletCharacter ℂ q) :
    ∑ u : (ZMod q)ˣ, χ u * χ'⁻¹ u =
      if χ = χ' then (Fintype.card (ZMod q)ˣ : ℂ) else 0 := by
  have h : ∀ u : (ZMod q)ˣ, χ u * χ'⁻¹ u = (χ * χ'⁻¹) u := fun u => rfl
  simp_rw [h]
  split_ifs with he
  · subst he
    simp [mul_inv_cancel]
  · have hne : χ * χ'⁻¹ ≠ 1 := fun h1 => he (by
      have := congrArg (· * χ') h1; simpa using this)
    have := MulChar.sum_eq_zero_of_ne_one hne
    have e := sum_units_eq (χ * χ'⁻¹) (fun _ => 1)
    simp only [one_mul] at e
    rw [e, this]

theorem fourier_three (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : HeckeRing.GL2.Newform M 2) (hF : E.IsNewformOf F) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) (n : ℤ) :
    (∑ a : (ZMod (p ^ j))ˣ,
        (Scirc E F p j a : ℂ) * ZMod.stdAddChar (-(a : ZMod (p ^ j)) * (n : ZMod (p ^ j)))) /
          Fintype.card (ZMod (p ^ j))ˣ =
        1 / (period E : ℂ) *
          ((∑ χ ∈ Xchars p j, χ⁻¹ (n : ZMod (p ^ j)) * twistedL F χ) / (Xchars p j).card) := by
  have hpp := (Fact.out : p.Prime)
  obtain ⟨hcardX, hfacts⟩ := Xchars_facts p hp j hj
  have hΩ : (period E : ℂ) ≠ 0 := by
    exact_mod_cast (WeierstrassCurve.leastPositiveRealPeriod_neronLattice_pos E).ne'
  have hp1 : (p : ℂ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hpp.one_lt.ne'
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hG : (Fintype.card (ZMod (p ^ j))ˣ : ℂ) = (p : ℂ) ^ (j - 1) * ((p : ℂ) - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hpp (by omega)]
    push_cast [Nat.cast_sub hpp.one_le]; ring
  have hgs : ∀ χ ∈ Xchars p j, ∑ a : (ZMod (p ^ j))ˣ, χ a *
      ZMod.stdAddChar (-(a : ZMod (p ^ j)) * (n : ZMod (p ^ j))) =
        χ⁻¹ (n : ZMod (p ^ j)) * tau χ := by
    intro χ hχ
    have hprim : χ.IsPrimitive := (by simpa [Xchars] using hχ : χ.IsPrimitive ∧ _).1
    have heven : χ (-1) = 1 := (hfacts χ hχ).1
    have := sum_units_eq χ (fun a => ZMod.stdAddChar (-a * (n : ZMod (p ^ j))))
    simp_rw [mul_comm (χ _)] at this ⊢
    rw [this]
    have hg := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim (-(n : ZMod (p ^ j)))
    unfold gaussSum at hg
    simp only [AddChar.mulShift_apply] at hg
    have e : ∀ a : ZMod (p ^ j), ZMod.stdAddChar (-a * (n : ZMod (p ^ j))) * χ a =
        χ a * ZMod.stdAddChar (-(n : ZMod (p ^ j)) * a) := fun a => by ring_nf
    simp_rw [e, hg]
    unfold tau
    rw [show -(n : ZMod (p ^ j)) = -1 * n by ring, map_mul, MulChar.inv_apply_eq_inv' χ (-1),
      heven, inv_one, one_mul]
    rfl
  set e : (ZMod (p ^ j))ˣ → ℂ := fun a => ZMod.stdAddChar (-(a : ZMod (p ^ j)) * (n : ZMod (p ^ j)))
  set c : ℂ := 1 / ((p : ℂ) ^ (j - 1) * period E)
  have hsum : ∑ a : (ZMod (p ^ j))ˣ, (Scirc E F p j a : ℂ) * e a =
      c * ∑ χ ∈ Xchars p j, tau χ⁻¹ * twistedL F χ * (χ⁻¹ (n : ZMod (p ^ j)) * tau χ) := by
    simp_rw [fourier_one E F hF p hp j hj]
    rw [← Finset.sum_congr rfl fun χ hχ => congrArg (tau χ⁻¹ * twistedL F χ * ·) (hgs χ hχ)]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hsum, hG, hcardX]
  have htau : ∀ χ ∈ Xchars p j, tau χ⁻¹ * twistedL F χ * (χ⁻¹ (n : ZMod (p ^ j)) * tau χ) =
      (p : ℂ) ^ j * (χ⁻¹ (n : ZMod (p ^ j)) * twistedL F χ) := by
    intro χ hχ
    have := (hfacts χ hχ).2.2
    linear_combination (χ⁻¹ (n : ZMod (p ^ j)) * twistedL F χ) * this
  rw [Finset.sum_congr rfl htau, ← Finset.mul_sum]
  have hpj : (p : ℂ) ^ j = p * (p ^ (j - 2) * p) := by
    rw [← pow_succ, ← pow_succ']; congr 1; omega
  have hpj1 : (p : ℂ) ^ (j - 1) = p ^ (j - 2) * p := by
    rw [← pow_succ]; congr 1; omega
  rw [hpj, hpj1]
  push_cast [Nat.cast_sub hpp.one_le]
  have hpj2 : (p : ℂ) ^ (j - 2) ≠ 0 := pow_ne_zero _ hp0
  simp only [c]
  rw [hpj1]
  field_simp

open ComplexConjugate in
theorem fourier_two (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : HeckeRing.GL2.Newform M 2) (hF : E.IsNewformOf F) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) :
    avgG p j (fun a => Scirc E F p j a ^ 2) = (p - 1) / period E ^ 2 * secondMoment F p j := by
  have hpp := (Fact.out : p.Prime)
  obtain ⟨hcardX, hfacts⟩ := Xchars_facts p hp j hj
  have hΩr : (period E : ℝ) ≠ 0 := (WeierstrassCurve.leastPositiveRealPeriod_neronLattice_pos E).ne'
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  set c : ℂ := 1 / ((p : ℂ) ^ (j - 1) * period E)
  set w : DirichletCharacter ℂ (p ^ j) → ℂ := fun χ => tau χ⁻¹ * twistedL F χ
  have hc : conj c = c := by
    simp only [c, map_div₀, map_one, map_mul, map_pow, Complex.conj_natCast, Complex.conj_ofReal]
  have hS : ∀ a : (ZMod (p ^ j))ˣ, ((Scirc E F p j a ^ 2 : ℝ) : ℂ) =
      c * c * ∑ χ ∈ Xchars p j, ∑ χ' ∈ Xchars p j, w χ' * conj (w χ) * (χ' a * χ⁻¹ a) := by
    intro a
    have h1 := fourier_one E F hF p hp j hj a
    have h2 : (Scirc E F p j a : ℂ) = conj (Scirc E F p j a : ℂ) := (Complex.conj_ofReal _).symm
    push_cast
    rw [sq]
    nth_rewrite 2 [h2]
    rw [h1, map_mul, hc, map_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun χ' _ => ?_
    rw [map_mul, map_mul, ← MulChar.star_apply' χ, ← starRingEnd_apply]
    simp only [w, c, map_mul]; ring
  have hw : ∀ χ ∈ Xchars p j, w χ * conj (w χ) = (p : ℂ) ^ j * (‖twistedL F χ‖ ^ 2 : ℝ) := by
    intro χ hχ
    have hprim : χ.IsPrimitive := (by simpa [Xchars] using hχ : χ.IsPrimitive ∧ _).1
    simp only [w, map_mul]
    rw [show tau χ⁻¹ * twistedL F χ * (conj (tau χ⁻¹) * conj (twistedL F χ)) =
      (tau χ⁻¹ * conj (tau χ⁻¹)) * (twistedL F χ * conj (twistedL F χ)) by ring,
      Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    unfold tau
    rw [DirichletCharacter.norm_gaussSum_stdAddChar hprim.inv]
    push_cast
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  apply Complex.ofReal_injective
  unfold avgG secondMoment
  push_cast
  simp_rw [show ∀ a, ((Scirc E F p j a : ℂ)) ^ 2 = ((Scirc E F p j a ^ 2 : ℝ) : ℂ) by
    intro a; push_cast; rfl]
  simp_rw [hS, ← Finset.mul_sum]
  have hinner : ∑ i : (ZMod (p ^ j))ˣ, ∑ χ ∈ Xchars p j, ∑ χ' ∈ Xchars p j,
      w χ' * conj (w χ) * (χ' i * χ⁻¹ i) =
      (Fintype.card (ZMod (p ^ j))ˣ : ℂ) * ∑ χ ∈ Xchars p j, w χ * conj (w χ) := by
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, orth, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' (Xchars p j) χ, if_pos hχ]
    ring
  rw [hinner, Finset.sum_congr rfl hw, ← Finset.mul_sum]
  have hG : (Fintype.card (ZMod (p ^ j))ˣ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hX : ((Xchars p j).card : ℂ) = (p : ℂ) ^ (j - 2) * ((p : ℂ) - 1) := by
    rw [hcardX]; push_cast [Nat.cast_sub hpp.one_le]; ring
  rw [hX]
  have hpj : (p : ℂ) ^ j = p ^ (j - 2) * p * p := by
    rw [← pow_succ, ← pow_succ]; congr 1; omega
  have hpj1 : (p : ℂ) ^ (j - 1) = p ^ (j - 2) * p := by
    rw [← pow_succ]; congr 1; omega
  have hp1 : (p : ℂ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hpp.one_lt.ne'
  have hΩ : (period E : ℂ) ≠ 0 := by exact_mod_cast hΩr
  have hpj2 : (p : ℂ) ^ (j - 2) ≠ 0 := pow_ne_zero _ hp0
  simp only [c]
  rw [hpj, hpj1]
  field_simp
  push_cast; ring

end FourierAux

/-- §1, (fourier): the three Fourier identities for `S°`. -/
theorem fourier (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (hF : E.IsNewformOf F) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) :
    (∀ a : (ZMod (p ^ j))ˣ, (Scirc E F p j a : ℂ) =
        1 / ((p : ℂ) ^ (j - 1) * period E) *
          ∑ χ ∈ Xchars p j, χ a * tau χ⁻¹ * twistedL F χ) ∧
    avgG p j (fun a => Scirc E F p j a ^ 2) = (p - 1) / period E ^ 2 * secondMoment F p j ∧
    (∀ n : ℤ, (∑ a : (ZMod (p ^ j))ˣ,
        (Scirc E F p j a : ℂ) * ZMod.stdAddChar (-(a : ZMod (p ^ j)) * (n : ZMod (p ^ j)))) /
          Fintype.card (ZMod (p ^ j))ˣ =
        1 / (period E : ℂ) *
          ((∑ χ ∈ Xchars p j, χ⁻¹ (n : ZMod (p ^ j)) * twistedL F χ) / (Xchars p j).card)) := by
  exact ⟨FourierAux.fourier_one E F hF p hp j hj, FourierAux.fourier_two E F hF p hp j hj,
    FourierAux.fourier_three E F hF p hp j hj⟩

/-! ## §2. Small rational representatives -/

/-- §2, (scale): `log q ≍ p^s` with explicit constants `c₁, c₂`, for `q = p^j`. -/
def InScale (s c₁ c₂ : ℝ) (p j : ℕ) : Prop :=
  c₁ * (p : ℝ) ^ s ≤ Real.log ((p : ℝ) ^ j) ∧ Real.log ((p : ℝ) ^ j) ≤ c₂ * (p : ℝ) ^ s

/-- §2: height `max(|a|, b)` of a reduced fraction `a/b`, `b > 0`. -/
def ratHeight (r : ℚ) : ℝ := max (|(r.num : ℝ)|) (r.den : ℝ)

/-- §2: `a/b` is *tame modulo `Q = p^i`*: `p ∤ ab` and its residue belongs to `Δ` modulo `Q`. -/
def IsTame (p i : ℕ) (r : ℚ) : Prop :=
  ¬ (p : ℤ) ∣ r.num ∧ ¬ p ∣ r.den ∧
    ∃ η ∈ Delta p i, ((r.num : ZMod (p ^ i))) = (η : ZMod (p ^ i)) * (r.den : ZMod (p ^ i))

/-- §2/§3: the unit `ξ` modulo `p^i` has a rational representative `a/b` (`p ∤ ab`,
`a ≡ ξ b`) of height `≤ H`. -/
def HasRepOfHeight (p i : ℕ) (ξ : (ZMod (p ^ i))ˣ) (H : ℝ) : Prop :=
  ∃ r : ℚ, ratHeight r ≤ H ∧ ¬ (p : ℤ) ∣ r.num ∧ ¬ p ∣ r.den ∧
    (r.num : ZMod (p ^ i)) = (ξ : ZMod (p ^ i)) * (r.den : ZMod (p ^ i))

/-- §2: the multiplicative rank of a subset `S` of a field: the `ℤ`-rank (rank modulo torsion)
of the subgroup of `Kˣ` generated by the nonzero elements of `S`. -/
def mulRank {K : Type*} [Field K] (S : Set K) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ
    ((fun u : Kˣ => Additive.ofMul u) '' {u : Kˣ | (u : K) ∈ S}))

namespace PackAux
open NumberField

/-- algebraic numbers in `ℂ` of degree `≤ d` and multiplicative height `≤ B` -/
def ASet (d : ℕ) (B : ℝ) : Set ℂ :=
  {x : ℂ | IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ d ∧ absMulHeight₁ x ≤ B}

lemma ASet_finite (d : ℕ) (B : ℝ) : (ASet d B).Finite := TauCeti.finite_setOf_absMulHeight₁_le d B

/-- uniform lower bound for positive heights in degree `≤ d` -/
lemma exists_height_gap (d : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ x : ℂ, IsAlgebraic ℚ x →
    (minpoly ℚ x).natDegree ≤ d → 0 < absLogHeight₁ x → c ≤ absLogHeight₁ x := by
  set A := (ASet_finite d 2).toFinset.filter (fun x => 0 < absLogHeight₁ x)
  by_cases hA : A.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := A.exists_min_image absLogHeight₁ hA
    refine ⟨min (Real.log 2) (absLogHeight₁ x₀), lt_min (Real.log_pos (by norm_num))
      (Finset.mem_filter.mp hx₀).2, fun x hx hd hpos => ?_⟩
    by_cases hB : absMulHeight₁ x ≤ 2
    · exact (min_le_right _ _).trans (hmin x (Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr ⟨hx, hd, hB⟩, hpos⟩))
    · refine (min_le_left _ _).trans ?_
      rw [absLogHeight₁]
      exact Real.log_le_log (by norm_num) (not_le.mp hB).le
  · refine ⟨Real.log 2, Real.log_pos (by norm_num), fun x hx hd hpos => ?_⟩
    by_cases hB : absMulHeight₁ x ≤ 2
    · exact absurd ⟨x, Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr ⟨hx, hd, hB⟩, hpos⟩⟩ hA
    · rw [absLogHeight₁]
      exact Real.log_le_log (by norm_num) (not_le.mp hB).le

variable {K : Type} [Field K] [NumberField K]

lemma isAlgebraic (x : K) : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x

lemma emb_props (σ : K →ₐ[ℚ] ℂ) (x : K) : IsAlgebraic ℚ (σ x) ∧
    (minpoly ℚ (σ x)).natDegree ≤ Module.finrank ℚ K ∧
    absLogHeight₁ (σ x) = absLogHeight₁ x ∧ absMulHeight₁ (σ x) = absMulHeight₁ x := by
  refine ⟨(isAlgebraic x).algHom σ, ?_, absLogHeight₁_map σ.toRingHom x,
    absMulHeight₁_map σ.toRingHom x⟩
  rw [minpoly.algHom_eq σ σ.injective x]
  exact minpoly.natDegree_le x

lemma height_gap_K (d : ℕ) (c : ℝ) (hc : ∀ x : ℂ, IsAlgebraic ℚ x →
    (minpoly ℚ x).natDegree ≤ d → 0 < absLogHeight₁ x → c ≤ absLogHeight₁ x)
    (hK : Module.finrank ℚ K ≤ d) (x : K) (hx : 0 < absLogHeight₁ x) : c ≤ absLogHeight₁ x := by
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨h1, h2, h3, -⟩ := emb_props σ x
  rw [← h3] at hx ⊢
  exact hc _ h1 (h2.trans hK) hx

lemma height_torsion (t : K) (ht : IsOfFinOrder t) : absLogHeight₁ t = 0 :=
  (absLogHeight₁_eq_zero_iff (Algebra.IsIntegral.isIntegral t)).mpr (Or.inr ht)

lemma height_mul_torsion (w t : K) (ht : IsOfFinOrder t) :
    absLogHeight₁ (w * t) = absLogHeight₁ w := by
  have h0 := height_torsion t ht
  apply le_antisymm
  · have := absLogHeight₁_mul_le (isAlgebraic w) (isAlgebraic t); linarith
  · rcases eq_or_ne t 0 with rfl | ht0
    · exfalso
      obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
      rw [zero_pow hn.ne'] at h; exact zero_ne_one h
    have e : w = w * t * t⁻¹ := by field_simp
    have := absLogHeight₁_mul_le (isAlgebraic (w * t)) (isAlgebraic t⁻¹)
    rw [← e, absLogHeight₁_inv, h0] at this; linarith

lemma torsion_bound (d : ℕ) (hK : Module.finrank ℚ K ≤ d) :
    {t : K | IsOfFinOrder t}.Finite ∧ {t : K | IsOfFinOrder t}.ncard ≤ (ASet d 1).ncard := by
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hmaps : Set.MapsTo σ {t : K | IsOfFinOrder t} (ASet d 1) := by
    intro t ht
    obtain ⟨h1, h2, -, h4⟩ := emb_props σ t
    refine ⟨h1, h2.trans hK, ?_⟩
    rw [h4]
    have h0 := height_torsion t ht
    rw [absLogHeight₁] at h0
    have hge := one_le_absMulHeight₁ t
    rcases Real.log_eq_zero.mp h0 with h | h | h <;> linarith
  have hinj : Set.InjOn σ {t : K | IsOfFinOrder t} := σ.injective.injOn
  exact ⟨Set.Finite.of_finite_image ((ASet_finite d 1).subset (Set.image_subset_iff.mpr hmaps)) hinj,
    Set.ncard_le_ncard_of_injOn σ hmaps hinj (ASet_finite d 1)⟩

lemma card_le_core (r : ℕ) (c : ℝ) (hc0 : 0 < c)
    (hgap : ∀ x : K, 0 < absLogHeight₁ x → c ≤ absLogHeight₁ x) (N : ℕ)
    (htf : {t : K | IsOfFinOrder t}.Finite) (htors : {t : K | IsOfFinOrder t}.ncard ≤ N)
    (S : Finset K) (h0 : (0 : K) ∉ S) (hr : mulRank (S : Set K) ≤ r) (L : ℝ) (hL : 0 ≤ L)
    (hS : ∀ x ∈ S, absLogHeight₁ x ≤ L) : (S.card : ℝ) ≤ N * ((⌊2 * L / c⌋₊ + 1 : ℕ) : ℝ) ^ r := by
  classical
  set m : ℕ := ⌊2 * L / c⌋₊ + 1
  have hm0 : 0 < m := Nat.succ_pos _
  have hmc : 2 * L / c < m := by simp only [m]; push_cast; exact Nat.lt_floor_add_one _
  set U : Set (Additive Kˣ) := (fun u : Kˣ => Additive.ofMul u) '' {u : Kˣ | (u : K) ∈ S}
  have hUfin : U.Finite := by
    refine Set.Finite.image _ ?_
    exact (S.finite_toSet).preimage Units.val_injective.injOn
  set G := Submodule.span ℤ U
  have : Module.Finite ℤ G := Module.Finite.span_of_finite ℤ hUfin
  set G' := G ⧸ Submodule.torsion ℤ G
  set ι := Module.Free.ChooseBasisIndex ℤ G'
  set b : Module.Basis ι ℤ G' := Module.Free.chooseBasis ℤ G'
  have hι : Fintype.card ι ≤ r := by
    rw [← Module.finrank_eq_card_chooseBasisIndex]
    refine le_trans ?_ hr
    exact Module.finrank_le_finrank_of_rank_le_rank (by rw [Cardinal.lift_id, Cardinal.lift_id]; exact rank_quotient_le (Submodule.torsion ℤ G)) (Module.rank_lt_aleph0 ℤ G)
  have hmemG : ∀ x (hx : x ∈ S), Additive.ofMul (Units.mk0 x (fun h => h0 (h ▸ hx))) ∈ G :=
    fun x hx => Submodule.subset_span ⟨_, by simpa using hx, rfl⟩
  let φ : K → ι → ZMod m := fun x => if hx : x ∈ S then
    fun i => ((b.repr (Submodule.Quotient.mk ⟨_, hmemG x hx⟩)) i : ZMod m) else 0
  -- key claim: equal coordinates force a quotient of finite order
  have hkey : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → IsOfFinOrder (x / y) := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
    set gx : G := ⟨_, hmemG x hx⟩
    set gy : G := ⟨_, hmemG y hy⟩
    have hdvd : ∀ i, (m : ℤ) ∣ b.repr (Submodule.Quotient.mk gx - Submodule.Quotient.mk gy) i := by
      intro i
      have h1 := congrFun hxy i
      simp only [φ, dif_pos hx, dif_pos hy] at h1
      rw [map_sub, Finsupp.sub_apply]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast; rw [h1, sub_self]
    choose t ht using hdvd
    set z' : G' := b.equivFun.symm t
    have hw : Submodule.Quotient.mk gx - Submodule.Quotient.mk gy = (m : ℤ) • z' := by
      apply b.equivFun.injective
      ext i
      rw [map_smul, b.equivFun.apply_symm_apply, Module.Basis.equivFun_apply, ht i]
      simp
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ z'
    have htor : gx - gy - (m : ℤ) • z ∈ Submodule.torsion ℤ G := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_smul, hz, hw, sub_self]
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp htor
    have ha' : (a : ℤ) • ((gx : Additive Kˣ) - gy - (m : ℤ) • (z : Additive Kˣ)) = 0 := by
      have := congrArg Subtype.val ha; simpa [Submonoid.smul_def] using this
    set Z : Kˣ := Additive.toMul (z : Additive Kˣ)
    have hT : IsOfFinOrder (Units.mk0 x hx0 / Units.mk0 y hy0 / Z ^ m) := by
      rw [isOfFinOrder_iff_zpow_eq_one]
      refine ⟨a, nonZeroDivisors.coe_ne_zero a, ?_⟩
      have := congrArg Additive.toMul ha'
      simpa [gx, gy, Z, toMul_zsmul, toMul_sub, toMul_nsmul, zpow_natCast] using this
    set T := Units.mk0 x hx0 / Units.mk0 y hy0 / Z ^ m
    have hTK : IsOfFinOrder (T : K) := (Units.coeHom K).isOfFinOrder hT
    have hxy' : x / y = (Z : K) ^ m * (T : K) := by
      have : Units.mk0 x hx0 / Units.mk0 y hy0 = Z ^ m * T := by simp only [T]; rw [mul_div_cancel]
      have := congrArg Units.val this
      simpa using this
    have hhxy : absLogHeight₁ (x / y) ≤ 2 * L := by
      rw [div_eq_mul_inv]
      have := absLogHeight₁_mul_le (isAlgebraic x) (isAlgebraic y⁻¹)
      rw [absLogHeight₁_inv] at this
      linarith [hS x hx, hS y hy]
    rw [hxy', height_mul_torsion _ _ hTK, absLogHeight₁_pow] at hhxy
    have hZc : absLogHeight₁ (Z : K) < c := by
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
      have h2 : absLogHeight₁ (Z : K) ≤ 2 * L / m := by rw [le_div_iff₀ hm']; linarith
      refine lt_of_le_of_lt h2 ?_
      rw [div_lt_iff₀ hm']
      rw [div_lt_iff₀ hc0] at hmc
      linarith
    have hZ0 : absLogHeight₁ (Z : K) = 0 :=
      le_antisymm (not_lt.mp fun hpos => absurd (hgap _ hpos) (not_le.mpr hZc))
        (zero_le_absLogHeight₁ _)
    have hZfin : IsOfFinOrder (Z : K) :=
      ((absLogHeight₁_eq_zero_iff (Algebra.IsIntegral.isIntegral _)).mp hZ0).resolve_left
        Z.ne_zero
    rw [hxy']
    exact (hZfin.pow).mul hTK
  have hfib : ∀ v ∈ S.image φ, (S.filter (fun x => φ x = v)).card ≤ N := by
    intro v hv
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hv
    have hx₀0 : x₀ ≠ 0 := fun h => h0 (h ▸ hx₀)
    refine le_trans ?_ htors
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun y => x₀ / y) ?_ ?_ htf
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy
      exact hkey x₀ hx₀ y hy.1 hy.2.symm
    · intro y hy y' hy' he
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy hy'
      have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy.1)
      have hy0' : y' ≠ 0 := fun h => h0 (h ▸ hy'.1)
      simp only at he
      field_simp at he
      exact he.symm
  have h1 := Finset.card_le_mul_card_image S N hfib
  have h2 : (S.image φ).card ≤ m ^ r := by
    calc (S.image φ).card ≤ Fintype.card (ι → ZMod m) := Finset.card_le_univ _
      _ = m ^ Fintype.card ι := by rw [Fintype.card_fun, ZMod.card]
      _ ≤ m ^ r := Nat.pow_le_pow_right hm0 hι
  have : S.card ≤ N * m ^ r := h1.trans (Nat.mul_le_mul_left N h2)
  exact_mod_cast this

end PackAux

open PackAux NumberField in
/-- §2: height packing: a finite set of nonzero elements of a number field of degree `≤ d`,
of rank `≤ r` and absolute logarithmic height `≤ L`, has `O_{d,r}((1 + L)^r)` elements. -/
theorem height_packing (d r : ℕ) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
      ∀ S : Finset K, (0 : K) ∉ S → mulRank (S : Set K) ≤ r → ∀ L : ℝ, 0 ≤ L →
        (∀ x ∈ S, NumberField.absLogHeight₁ x ≤ L) → (S.card : ℝ) ≤ C * (1 + L) ^ r := by
  obtain ⟨c, hc0, hc⟩ := exists_height_gap d
  set N := (ASet d 1).ncard
  refine ⟨N * max 1 (2 / c) ^ r, fun K _ _ hK S h0 hr L hL hS => ?_⟩
  obtain ⟨htf, htors⟩ := torsion_bound (K := K) d hK
  have h := card_le_core r c hc0 (height_gap_K d c hc hK) N htf htors S h0 hr L hL hS
  refine h.trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  have hfl : (⌊2 * L / c⌋₊ : ℝ) ≤ 2 * L / c := Nat.floor_le (by positivity)
  push_cast
  calc (⌊2 * L / c⌋₊ : ℝ) + 1 ≤ 2 * L / c + 1 := by linarith
    _ = 2 / c * L + 1 := by ring
    _ ≤ max 1 (2 / c) * L + max 1 (2 / c) * 1 := by
        gcongr
        · exact le_max_right _ _
        · rw [mul_one]; exact le_max_left _ _
    _ = max 1 (2 / c) * (1 + L) := by ring

namespace RankAux

lemma exists_indep {M : Type} [AddCommGroup M] (s : Set M) (hs : s.Finite) (k : ℕ)
    (h : k ≤ Module.finrank ℤ (Submodule.span ℤ s)) :
    ∃ v : Fin k → M, (∀ i, v i ∈ s) ∧ LinearIndependent ℤ v := by
  obtain ⟨b, hbs, -, hb, a, ha, hspan⟩ := exists_linearIndepOn_extension_smul_mem_span
    (v := id) (linearIndepOn_empty ℤ id) (Set.empty_subset s) (by simpa using hs)
  simp only [Set.image_id] at hspan
  have hbfin : b.Finite := hs.subset hbs
  -- the map `m ↦ a • m` from `span s` to `span b`
  let f : Submodule.span ℤ s →ₗ[ℤ] Submodule.span ℤ b :=
    { toFun := fun m => ⟨a • (m : M), hspan m m.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun r x => by ext; simp [smul_comm a r] }
  have hker : Module.rank ℤ (LinearMap.ker f) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    refine ⟨a, ha, ?_⟩
    have hx := x.2
    rw [LinearMap.mem_ker] at hx
    ext
    have := congrArg Subtype.val hx
    exact this
  have hrank : Module.rank ℤ (Submodule.span ℤ s) ≤ Module.rank ℤ (Submodule.span ℤ b) := by
    rw [← LinearMap.rank_range_add_rank_ker f, hker, add_zero]
    exact Submodule.rank_le _
  have hbrank : Module.rank ℤ (Submodule.span ℤ b) = Cardinal.mk b := by
    have := rank_span_set (R := ℤ) (hb.id_image)
    rwa [Set.image_id] at this
  have hk : k ≤ hbfin.toFinset.card := by
    refine h.trans ?_
    have h1 := Module.finrank_le_finrank_of_rank_le_rank (R := ℤ)
      (M := Submodule.span ℤ s) (N := Submodule.span ℤ b)
      (by simpa using hrank) (by rw [hbrank]; exact Cardinal.mk_set_lt_aleph0_iff.mpr hbfin)
    refine h1.trans ?_
    rw [Module.finrank, hbrank]
    calc Cardinal.toNat (Cardinal.mk b) = Nat.card b := rfl
      _ = b.ncard := Nat.card_coe_set_eq b
      _ = hbfin.toFinset.card := Set.ncard_eq_toFinset_card b hbfin
      _ ≤ _ := le_rfl
  obtain ⟨e⟩ : Nonempty (Fin k ↪ hbfin.toFinset) := Function.Embedding.nonempty_of_card_le
    (by simpa using hk)
  refine ⟨fun i => (e i : M), fun i => hbs ((Set.Finite.mem_toFinset _).mp (e i).2), ?_⟩
  have := hb.comp (fun i => (⟨e i, (Set.Finite.mem_toFinset _).mp (e i).2⟩ : b))
    (fun i j hij => e.injective (Subtype.ext (by simpa using hij)))
  simpa [Function.comp_def] using this

section RatRes
variable {p : ℕ} [hpf : Fact p.Prime]

/-- `a/b` represents `η` modulo `p^i` -/
def Rep (i : ℕ) (r : ℚ) (η : (ZMod (p ^ i))ˣ) : Prop :=
  (r.num : ZMod (p ^ i)) = (η : ZMod (p ^ i)) * (r.den : ZMod (p ^ i))

/-- `p` divides neither numerator nor denominator -/
def Good (p : ℕ) (r : ℚ) : Prop := ¬ (p : ℤ) ∣ r.num ∧ ¬ p ∣ r.den

lemma den_isUnit (i : ℕ) {r : ℚ} (h : ¬ p ∣ r.den) : IsUnit ((r.den : ZMod (p ^ i))) := by
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hpf.out).mpr h)))

lemma Good.mul {r s : ℚ} (hr : Good p r) (hs : Good p s) : Good p (r * s) := by
  have hp := hpf.out
  have e := Rat.mul_num_den' r s
  have hden : ¬ p ∣ (r * s).den := fun h => by
    have := h.trans (Rat.mul_den_dvd r s)
    rcases (Nat.Prime.dvd_mul hp).mp this with h1 | h1
    · exact hr.2 h1
    · exact hs.2 h1
  refine ⟨fun h => ?_, hden⟩
  have h1 : (p : ℤ) ∣ r.num * s.num * (r * s).den := by
    rw [← e]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd h1 with h2 | h2
  · rcases hpz.dvd_or_dvd h2 with h3 | h3
    · exact hr.1 h3
    · exact hs.1 h3
  · exact hden (Int.natCast_dvd_natCast.mp h2)

lemma Good.pow {r : ℚ} (hr : Good p r) (n : ℕ) : Good p (r ^ n) := by
  induction n with
  | zero => exact ⟨by simp [Int.natCast_dvd, hpf.out.one_lt.ne'], by simp [hpf.out.one_lt.ne']⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hr

lemma Rep.mul (i : ℕ) {r s : ℚ} {η θ : (ZMod (p ^ i))ˣ} (hr : Good p r) (hs : Good p s)
    (h1 : Rep i r η) (h2 : Rep i s θ) : Rep i (r * s) (η * θ) := by
  have e := congrArg (fun z : ℤ => (z : ZMod (p ^ i))) (Rat.mul_num_den' r s)
  simp only [Int.cast_mul, Int.cast_natCast] at e
  unfold Rep at *
  rw [h1, h2] at e
  have hu := (den_isUnit i hr.2).mul (den_isUnit i hs.2)
  apply hu.mul_left_cancel
  rw [Units.val_mul]
  linear_combination e

lemma Rep.pow (i : ℕ) {r : ℚ} {η : (ZMod (p ^ i))ˣ} (h : Rep i r η) (n : ℕ) : Rep i (r ^ n) (η ^ n) := by
  unfold Rep at *
  rw [Rat.num_pow, Rat.den_pow]; push_cast; rw [h, mul_pow]

lemma ratHeight_mul_le (r s : ℚ) : ratHeight (r * s) ≤ ratHeight r * ratHeight s := by
  have e := Rat.mul_num_den' r s
  have hd := Nat.le_of_dvd (Nat.mul_pos r.pos s.pos) (Rat.mul_den_dvd r s)
  have hr1 : (1 : ℝ) ≤ ratHeight r := le_max_of_le_right (by exact_mod_cast r.pos)
  have hs1 : (1 : ℝ) ≤ ratHeight s := le_max_of_le_right (by exact_mod_cast s.pos)
  unfold ratHeight at *
  apply max_le
  · have e' : |((r * s).num : ℝ)| * (r.den * s.den) = |(r.num : ℝ)| * |(s.num : ℝ)| * (r * s).den := by
      have := congrArg (fun z : ℤ => |(z : ℝ)|) e
      simp only [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast] at this
      linarith
    have hpos : (0 : ℝ) < r.den * s.den := by positivity
    have hle : |((r * s).num : ℝ)| * (r.den * s.den) ≤ |(r.num : ℝ)| * |(s.num : ℝ)| * (r.den * s.den) := by
      rw [e']; gcongr; exact_mod_cast hd
    have := le_of_mul_le_mul_right hle hpos
    exact this.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _)
      (by positivity))
  · calc ((r * s).den : ℝ) ≤ r.den * s.den := by exact_mod_cast hd
      _ ≤ _ := mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity)

lemma ratHeight_one : ratHeight 1 = 1 := by simp [ratHeight]

lemma one_le_ratHeight (r : ℚ) : 1 ≤ ratHeight r := le_max_of_le_right (by exact_mod_cast r.pos)

lemma ratHeight_pow_le (r : ℚ) (n : ℕ) : ratHeight (r ^ n) ≤ ratHeight r ^ n := by
  induction n with
  | zero => simp [ratHeight_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (ratHeight_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (by linarith [one_le_ratHeight r]))

/-- two fractions of small height with the same residue are equal -/
lemma eq_of_rep (i : ℕ) (hQ : 4 < (p : ℝ) ^ i) {u v : ℚ} {η : (ZMod (p ^ i))ˣ}
    (hu : Rep i u η) (hv : Rep i v η) (hHu : ratHeight u ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ))
    (hHv : ratHeight v ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)) : u = v := by
  have hcong : ((u.num * v.den - v.num * u.den : ℤ) : ZMod (p ^ i)) = 0 := by
    unfold Rep at hu hv; push_cast; rw [hu, hv]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcong
  have hsmall : |((u.num * v.den - v.num * u.den : ℤ) : ℝ)| < (p : ℝ) ^ i := by
    have hQ0 : (0 : ℝ) ≤ (p : ℝ) ^ i := by positivity
    set R := ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)
    have hR4 : R ^ 4 = (p : ℝ) ^ i := by
      simp only [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0]; norm_num
    have hR2 : R * R * (R * R) = (p : ℝ) ^ i := by rw [← hR4]; ring
    have hRR : 2 < R * R := by nlinarith [sq_nonneg (R * R)]
    unfold ratHeight at hHu hHv
    have h1 : |(u.num : ℝ)| ≤ R := le_trans (le_max_left _ _) hHu
    have h2 : (u.den : ℝ) ≤ R := le_trans (le_max_right _ _) hHu
    have h3 : |(v.num : ℝ)| ≤ R := le_trans (le_max_left _ _) hHv
    have h4 : (v.den : ℝ) ≤ R := le_trans (le_max_right _ _) hHv
    push_cast
    calc |(u.num : ℝ) * v.den - v.num * u.den| ≤ |(u.num : ℝ)| * v.den + |(v.num : ℝ)| * u.den := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      _ ≤ R * R + R * R := by gcongr
      _ < _ := by nlinarith
  have hzero : u.num * v.den - v.num * u.den = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hcong
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hne hk
    have : (p : ℝ) ^ i ≤ |((u.num * v.den - v.num * u.den : ℤ) : ℝ)| := by
      rw [hk]; push_cast; rw [abs_mul, abs_of_pos (by positivity)]
      have : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      nlinarith [pow_pos (show (0 : ℝ) < p by exact_mod_cast hpf.out.pos) i]
    linarith
  rw [← Rat.num_div_den u, ← Rat.num_div_den v]
  have hu0 : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
  have hv0 : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
  rw [div_eq_div_iff hu0 hv0]
  exact_mod_cast sub_eq_zero.mp hzero

end RatRes

lemma eventually_cube (a s : ℝ) (ha : 0 < a) (hs : 1 / 3 < s) :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x → x < (a * x ^ s / Real.log x) ^ 3 := by
  set ε := (s - 1 / 3) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  set γ := (3 * s - 1) / 2
  have hγ : 0 < γ := by simp only [γ]; linarith
  set A := (a * ε) ^ 3
  have hA : 0 < A := by positivity
  refine ⟨max 2 ((A⁻¹) ^ (1 / γ) + 1), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hle : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hε
  have hxε : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
  -- lower bound for the base
  have hbase : a * ε * x ^ (s - ε) ≤ a * x ^ s / Real.log x := by
    rw [le_div_iff₀ hlog]
    calc a * ε * x ^ (s - ε) * Real.log x ≤ a * ε * x ^ (s - ε) * (x ^ ε / ε) := by
          gcongr
      _ = a * x ^ s := by
          rw [Real.rpow_sub hx0]; field_simp
  have hpow : x < A * x ^ (3 * (s - ε)) := by
    have hbig : A⁻¹ < x ^ γ := by
      have h1 : (A⁻¹) ^ (1 / γ) < x := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hx)
      have := Real.rpow_lt_rpow (by positivity) h1 hγ
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one] at this
    have e : 3 * (s - ε) = 1 + γ := by simp only [ε, γ]; ring
    rw [e, Real.rpow_add hx0, Real.rpow_one]
    have := mul_lt_mul_of_pos_left hbig hA
    rw [mul_inv_cancel₀ hA.ne'] at this
    nlinarith
  calc x < A * x ^ (3 * (s - ε)) := hpow
    _ = (a * ε * x ^ (s - ε)) ^ 3 := by
        simp only [A]
        rw [mul_pow (a * ε), ← Real.rpow_natCast (x ^ (s - ε)), ← Real.rpow_mul hx0.le]
        push_cast; ring_nf
    _ ≤ _ := by gcongr

section Cube
variable {p : ℕ} [hpf : Fact p.Prime]

lemma cube_le (i K : ℕ) (hi : 1 ≤ i) (hQ : 4 < (p : ℝ) ^ i) (B : ℝ) (hB : 0 ≤ B)
    (hK : ((p : ℝ) ^ B) ^ (3 * K) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ))
    (u : Fin 3 → ℚˣ) (hind : LinearIndependent ℤ (fun k => Additive.ofMul (u k)))
    (hgood : ∀ k, Good p (u k)) (η : Fin 3 → (ZMod (p ^ i))ˣ) (hη : ∀ k, η k ∈ Delta p i)
    (hrep : ∀ k, Rep i (u k) (η k)) (hH : ∀ k, ratHeight (u k) ≤ (p : ℝ) ^ B) :
    (K + 1) ^ 3 ≤ p - 1 := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ B := Real.one_le_rpow (by exact_mod_cast hpf.out.one_lt.le) hB
  let P : (Fin 3 → Fin (K + 1)) → ℚ := fun e =>
    (u 0 : ℚ) ^ (e 0 : ℕ) * (u 1 : ℚ) ^ (e 1 : ℕ) * (u 2 : ℚ) ^ (e 2 : ℕ)
  let θ : (Fin 3 → Fin (K + 1)) → (ZMod (p ^ i))ˣ := fun e =>
    η 0 ^ (e 0 : ℕ) * η 1 ^ (e 1 : ℕ) * η 2 ^ (e 2 : ℕ)
  have hθΔ : ∀ e, θ e ∈ Delta p i := fun e =>
    mul_mem (mul_mem (pow_mem (hη 0) _) (pow_mem (hη 1) _)) (pow_mem (hη 2) _)
  have hPrep : ∀ e, Rep i (P e) (θ e) := by
    intro e
    have g0 := (hgood 0).pow (e 0 : ℕ)
    have g1 := (hgood 1).pow (e 1 : ℕ)
    have g2 := (hgood 2).pow (e 2 : ℕ)
    exact Rep.mul i (g0.mul g1) g2 (Rep.mul i g0 g1 ((hrep 0).pow i _) ((hrep 1).pow i _))
      ((hrep 2).pow i _)
  have hPH : ∀ e, ratHeight (P e) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ) := by
    intro e
    have hk : ∀ k, ratHeight ((u k : ℚ) ^ (e k : ℕ)) ≤ ((p : ℝ) ^ B) ^ K := fun k =>
      (ratHeight_pow_le _ _).trans ((pow_le_pow_left₀ (by linarith [one_le_ratHeight (u k : ℚ)])
        (hH k) _).trans (pow_le_pow_right₀ hp1 (Nat.lt_succ_iff.mp (e k).2)))
    refine le_trans ?_ hK
    calc ratHeight (P e) ≤ ratHeight ((u 0 : ℚ) ^ (e 0 : ℕ) * (u 1 : ℚ) ^ (e 1 : ℕ)) *
          ratHeight ((u 2 : ℚ) ^ (e 2 : ℕ)) := ratHeight_mul_le _ _
      _ ≤ (ratHeight ((u 0 : ℚ) ^ (e 0 : ℕ)) * ratHeight ((u 1 : ℚ) ^ (e 1 : ℕ))) *
          ratHeight ((u 2 : ℚ) ^ (e 2 : ℕ)) := by
          gcongr
          · linarith [one_le_ratHeight ((u 2 : ℚ) ^ (e 2 : ℕ))]
          · exact ratHeight_mul_le _ _
      _ ≤ (((p : ℝ) ^ B) ^ K * ((p : ℝ) ^ B) ^ K) * ((p : ℝ) ^ B) ^ K := by
          have n0 := one_le_ratHeight ((u 0 : ℚ) ^ (e 0 : ℕ))
          have n1 := one_le_ratHeight ((u 1 : ℚ) ^ (e 1 : ℕ))
          have n2 := one_le_ratHeight ((u 2 : ℚ) ^ (e 2 : ℕ))
          have hpos : (0 : ℝ) ≤ ((p : ℝ) ^ B) ^ K := by positivity
          exact mul_le_mul (mul_le_mul (hk 0) (hk 1) (by linarith) hpos) (hk 2) (by linarith)
            (by positivity)
      _ = ((p : ℝ) ^ B) ^ (3 * K) := by ring
  have hinj : Function.Injective (fun e => (⟨θ e, hθΔ e⟩ : Delta p i)) := by
    intro e e' hee
    have hθ : θ e = θ e' := congrArg Subtype.val hee
    have hP : P e = P e' := eq_of_rep i hQ (hPrep e) (hθ ▸ hPrep e') (hPH e) (hPH e')
    -- independence
    have hU : (u 0 ^ (e 0 : ℕ) * u 1 ^ (e 1 : ℕ) * u 2 ^ (e 2 : ℕ)) =
        u 0 ^ (e' 0 : ℕ) * u 1 ^ (e' 1 : ℕ) * u 2 ^ (e' 2 : ℕ) := by
      ext; simpa [P] using hP
    have hA := congrArg Additive.ofMul hU
    simp only [ofMul_mul, ofMul_pow] at hA
    have hz := Fintype.linearIndependent_iff.mp hind
      (fun k => ((e k : ℕ) : ℤ) - ((e' k : ℕ) : ℤ)) (by
        simp only [Fin.sum_univ_three, sub_smul, natCast_zsmul]
        rw [show (0 : Additive ℚˣ) = _ - _ from (sub_eq_zero.mpr hA).symm]
        abel)
    funext k
    have := hz k
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  have hD := card_Delta p i hi (delta_reduction_bijective p 1 i le_rfl hi)
  rw [Nat.card_eq_fintype_card] at hD
  rwa [hD] at hcard

end Cube

end RankAux

open RankAux in
/-- §2: "For fixed `B > 0` the tame fractions of height `≤ p^B` have rank at most two"
(modulo `Q = p^i` with `log Q ≍ log q`, i.e. `c₃ j ≤ i ≤ c₄ j`, under (scale)). -/
theorem tame_rank_le_two (s c₁ c₂ c₃ c₄ B : ℝ) (hs : 1 / 3 < s ∧ s < 1)
    (hc : 0 < c₁ ∧ c₁ ≤ c₂) (hc' : 0 < c₃ ∧ c₃ ≤ c₄) (hB : 0 < B) :
    ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j i : ℕ, InScale s c₁ c₂ p j →
      c₃ * j ≤ i → (i : ℝ) ≤ c₄ * j →
        mulRank {r : ℚ | IsTame p i r ∧ ratHeight r ≤ (p : ℝ) ^ B} ≤ 2 := by
  set a := c₃ * c₁ / (12 * (B + 1))
  have ha : 0 < a := by have := hc.1; have := hc'.1; positivity
  obtain ⟨X, hX1, hX⟩ := eventually_cube a s ha hs.1
  refine ⟨max 5 ⌈X⌉₊, fun p hpf hP j i hscale hi1 hi2 => ?_⟩
  have hpp := hpf.out
  have hp5 : 5 ≤ p := le_trans (le_max_left _ _) hP
  have hpX : X ≤ (p : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast le_trans (le_max_right _ _) hP)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
  -- `j` and `i` are positive
  have hjlog : c₁ * (p : ℝ) ^ s ≤ j * Real.log p := by
    have := hscale.1; rwa [Real.log_pow] at this
  have hj : (c₁ * (p : ℝ) ^ s) / Real.log p ≤ j := by rw [div_le_iff₀ hlogp]; exact hjlog
  have hjpos : (0 : ℝ) < j := lt_of_lt_of_le (by
    have := hc.1; have := Real.rpow_pos_of_pos hp0 s; positivity) hj
  have hipos : (0 : ℝ) < i := lt_of_lt_of_le (by have := hc'.1; positivity) hi1
  have hi : 1 ≤ i := by exact_mod_cast hipos
  have hQ : 4 < (p : ℝ) ^ i := by
    calc (4 : ℝ) < 5 := by norm_num
      _ ≤ p := by exact_mod_cast hp5
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hpp.one_lt.le) hi
  set K := ⌊(i : ℝ) / (12 * (B + 1))⌋₊
  have hK : ((p : ℝ) ^ B) ^ (3 * K) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ) := by
    have hKle : (K : ℝ) ≤ i / (12 * (B + 1)) := Nat.floor_le (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_lt.le)
    have : B * (3 * K) ≤ B * (3 * (i / (12 * (B + 1)))) := by gcongr
    calc B * ((3 * K : ℕ) : ℝ) = B * (3 * K) := by push_cast; ring
      _ ≤ B * (3 * (i / (12 * (B + 1)))) := this
      _ ≤ i * (1 / 4) := by
        rw [show B * (3 * (i / (12 * (B + 1)))) = (i / 4) * (B / (B + 1)) by field_simp; ring]
        have : B / (B + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        nlinarith
  by_contra hcon
  push Not at hcon
  set T := {r : ℚ | IsTame p i r ∧ ratHeight r ≤ (p : ℝ) ^ B}
  -- finiteness of `T`
  have hTfin : T.Finite := by
    set N := ⌊(p : ℝ) ^ B⌋₊
    refine ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc 1 N).finite_toSet.image
      (fun nd : ℤ × ℕ => (nd.1 : ℚ) / nd.2)).subset ?_
    intro r hr
    have hH := hr.2
    unfold ratHeight at hH
    refine ⟨(r.num, r.den), ?_, Rat.num_div_den r⟩
    have h1 : r.num.natAbs ≤ N := Nat.le_floor (by
      have := le_trans (le_max_left _ _) hH; rwa [← Int.cast_abs, Int.abs_eq_natAbs] at this)
    have h2 : r.den ≤ N := Nat.le_floor (le_trans (le_max_right _ _) hH)
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, r.pos, h2⟩
  set U : Set (Additive ℚˣ) := (fun u : ℚˣ => Additive.ofMul u) '' {u : ℚˣ | (u : ℚ) ∈ T}
  have hUfin : U.Finite := (hTfin.preimage Units.val_injective.injOn).image _
  obtain ⟨v, hvU, hvind⟩ := exists_indep U hUfin 3 hcon
  choose u hu hvu using hvU
  have hind : LinearIndependent ℤ (fun k => Additive.ofMul (u k)) := by
    have : (fun k => Additive.ofMul (u k)) = v := funext hvu
    rwa [this]
  have hT' : ∀ k, IsTame p i (u k) ∧ ratHeight (u k) ≤ (p : ℝ) ^ B := hu
  choose η hη hrep using fun k => (hT' k).1.2.2
  have hcube := cube_le i K hi hQ B hB.le hK u hind (fun k => ⟨(hT' k).1.1, (hT' k).1.2.1⟩) η hη
    hrep (fun k => (hT' k).2)
  -- but `K + 1` is too large
  have hK1 : a * (p : ℝ) ^ s / Real.log p < K + 1 := by
    have hfl : (i : ℝ) / (12 * (B + 1)) < K + 1 := Nat.lt_floor_add_one _
    refine lt_of_le_of_lt ?_ hfl
    calc a * (p : ℝ) ^ s / Real.log p = c₃ * ((c₁ * (p : ℝ) ^ s) / Real.log p) / (12 * (B + 1)) := by
          simp only [a]; field_simp
      _ ≤ c₃ * j / (12 * (B + 1)) := by gcongr; exact hc'.1.le
      _ ≤ i / (12 * (B + 1)) := by gcongr
  have hbig := hX p hpX
  have : (p : ℝ) < ((K + 1 : ℕ) : ℝ) ^ 3 := by
    refine hbig.trans_le ?_
    push_cast
    gcongr
  have hcube' : (((K + 1) ^ 3 : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hcube
  push_cast at hcube' this
  rw [Nat.cast_sub hpp.one_le] at hcube'
  push_cast at hcube'
  linarith

namespace TailAux

lemma mulRank_mono {K : Type} [Field K] {S T : Set K} (hST : S ⊆ T) (hT : T.Finite) :
    mulRank S ≤ mulRank T := by
  unfold mulRank
  have hfin : ((fun u : Kˣ => Additive.ofMul u) '' {u : Kˣ | (u : K) ∈ T}).Finite :=
    (hT.preimage Units.val_injective.injOn).image _
  have : Module.Finite ℤ (Submodule.span ℤ ((fun u : Kˣ => Additive.ofMul u) '' {u : Kˣ | (u : K) ∈ T})) :=
    Module.Finite.span_of_finite ℤ hfin
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono fun u hu => hST hu))

lemma finite_height_le (X : ℝ) : {r : ℚ | ratHeight r ≤ X}.Finite := by
  set N := ⌊X⌋₊
  refine ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc 1 N).finite_toSet.image
    (fun nd : ℤ × ℕ => (nd.1 : ℚ) / nd.2)).subset ?_
  intro r hH
  simp only [Set.mem_setOf_eq] at hH
  unfold ratHeight at hH
  refine ⟨(r.num, r.den), ?_, Rat.num_div_den r⟩
  have h1 : r.num.natAbs ≤ N := Nat.le_floor (by
    have := le_trans (le_max_left _ _) hH; rwa [← Int.cast_abs, Int.abs_eq_natAbs] at this)
  have h2 : r.den ≤ N := Nat.le_floor (le_trans (le_max_right _ _) hH)
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, r.pos, h2⟩

/-- the summand of (tail) -/
noncomputable def fT (a b : ℕ) : ℝ :=
  (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (a * b)) / Real.sqrt (a * b)

lemma term_bound : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    fT a b ≤ C₀ * ((a * b : ℕ) : ℝ) ^ (-(17 / 40 : ℝ)) := by
  obtain ⟨C, hC, hd⟩ := TauCeti.exists_pos_card_divisors_le_rpow (ε := 1 / 40) (by norm_num)
  refine ⟨C ^ 4 * 41, by positivity, fun a b ha hb => ?_⟩
  have hab : (1 : ℝ) ≤ ((a * b : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  set x : ℝ := ((a * b : ℕ) : ℝ)
  have hx0 : 0 < x := by linarith
  have hda := hd a
  have hdb := hd b
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlog : 1 + Real.log x ≤ 41 * x ^ (1 / 40 : ℝ) := by
    have := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 40 by norm_num)
    have h1 : (1 : ℝ) ≤ x ^ (1 / 40 : ℝ) := Real.one_le_rpow hab (by norm_num)
    linarith
  have hdd : (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 ≤ C ^ 4 * x ^ (1 / 20 : ℝ) := by
    have ea : ((a : ℝ) ^ (1 / 40 : ℝ)) ^ 2 = (a : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have eb : ((b : ℝ) ^ (1 / 40 : ℝ)) ^ 2 = (b : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have e : x ^ (1 / 20 : ℝ) = ((a : ℝ) ^ (1 / 40 : ℝ)) ^ 2 * ((b : ℝ) ^ (1 / 40 : ℝ)) ^ 2 := by
      rw [ea, eb]; simp only [x]; push_cast
      exact Real.mul_rpow (by positivity) (by positivity)
    rw [e]
    have h1 : (a.divisors.card : ℝ) ^ 2 ≤ (C * (a : ℝ) ^ (1 / 40 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hda 2
    have h2 : (b.divisors.card : ℝ) ^ 2 ≤ (C * (b : ℝ) ^ (1 / 40 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdb 2
    calc _ ≤ (C * (a : ℝ) ^ (1 / 40 : ℝ)) ^ 2 * (C * (b : ℝ) ^ (1 / 40 : ℝ)) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  unfold fT
  have hsq : Real.sqrt ((a : ℝ) * b) = x ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; simp [x]
  rw [hsq, div_le_iff₀ (by positivity)]
  have hlog0 : 0 ≤ 1 + Real.log ((a : ℝ) * b) := by
    have : 0 ≤ Real.log ((a : ℝ) * b) := Real.log_nonneg (by simpa [x] using hab)
    linarith
  have e2 : Real.log ((a : ℝ) * b) = Real.log x := by simp [x]
  rw [e2] at hlog0 ⊢
  calc _ ≤ C ^ 4 * x ^ (1 / 20 : ℝ) * (41 * x ^ (1 / 40 : ℝ)) :=
        mul_le_mul hdd hlog (by linarith) (by positivity)
    _ = C ^ 4 * 41 * (x ^ (1 / 20 : ℝ) * x ^ (1 / 40 : ℝ)) := by ring
    _ = C ^ 4 * 41 * x ^ (-(17 / 40 : ℝ)) * x ^ (1 / 2 : ℝ) := by
        have e3 : x ^ (1 / 20 : ℝ) * x ^ (1 / 40 : ℝ) = x ^ (-(17 / 40) : ℝ) * x ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
        rw [e3]; ring

lemma log_sq_bound : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ 2 ≤ C * x ^ (1 / 16 : ℝ) := by
  refine ⟨33 ^ 2, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 32 by norm_num)
  have h1 : (1 : ℝ) ≤ x ^ (1 / 32 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have h2 : 1 + Real.log x ≤ 33 * x ^ (1 / 32 : ℝ) := by linarith
  have h3 : 0 ≤ 1 + Real.log x := by have := Real.log_nonneg hx; linarith
  calc (1 + Real.log x) ^ 2 ≤ (33 * x ^ (1 / 32 : ℝ)) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ = 33 ^ 2 * x ^ (1 / 16 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 32 : ℝ)), ← Real.rpow_mul hx0.le]; norm_num

lemma frac_num_den {a b : ℕ} (hb : 1 ≤ b) (hab : Nat.Coprime a b) :
    ((a : ℚ) / b).num = a ∧ ((a : ℚ) / b).den = b := by
  have h1 := Rat.num_div_eq_of_coprime (a := (a : ℤ)) (b := (b : ℤ)) (by exact_mod_cast hb)
    (by simpa using hab)
  have h2 := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (b : ℤ)) (by exact_mod_cast hb)
    (by simpa using hab)
  push_cast at h1 h2
  exact ⟨h1, by exact_mod_cast h2⟩

lemma frac_height {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Nat.Coprime a b) :
    ratHeight ((a : ℚ) / b) ≤ (a : ℝ) * b := by
  obtain ⟨h1, h2⟩ := frac_num_den hb hab
  unfold ratHeight
  rw [h1, h2]
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  push_cast
  rw [abs_of_nonneg (by positivity)]
  exact max_le (by nlinarith) (by nlinarith)

lemma frac_inj {a b a' b' : ℕ} (hb : 1 ≤ b) (hb' : 1 ≤ b') (h : Nat.Coprime a b)
    (h' : Nat.Coprime a' b') (he : (a : ℚ) / b = (a' : ℚ) / b') : a = a' ∧ b = b' := by
  obtain ⟨n1, d1⟩ := frac_num_den hb h
  obtain ⟨n2, d2⟩ := frac_num_den hb' h'
  rw [he] at n1 d1
  exact ⟨by exact_mod_cast n1.symm.trans n2, d1.symm.trans d2⟩

lemma absLogHeight_rat (r : ℚ) : NumberField.absLogHeight₁ r = Real.log (ratHeight r) := by
  have := NumberField.absLogHeight₁_ratCast (F := ℚ) r
  simp only [Rat.cast_id] at this
  rw [this, Height.logHeight₁, Rat.mulHeight₁_eq_max]
  unfold ratHeight
  congr 1
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]

end TailAux

open TailAux RankAux in
/-- §2, (tail): the sum over positive tame fractions `a/b` modulo `Q = p^i` with
`L < ab ≤ Q^{1/4}` of `d(a)² d(b)² (1 + log ab)/√(ab)` is `≪ L^{-1/4} + p^{-1/4}`. -/
theorem tail (s c₁ c₂ c₃ c₄ : ℝ) (hs : 1 / 3 < s ∧ s < 1) (hc : 0 < c₁ ∧ c₁ ≤ c₂)
    (hc' : 0 < c₃ ∧ c₃ ≤ c₄) :
    ∃ C : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j i : ℕ, InScale s c₁ c₂ p j →
      c₃ * j ≤ i → (i : ℝ) ≤ c₄ * j → ∀ L : ℝ, 1 ≤ L →
        (∑ ab ∈ (Finset.Icc 1 (p ^ i) ×ˢ Finset.Icc 1 (p ^ i)).filter (fun ab =>
            Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧ L < (ab.1 * ab.2 : ℝ) ∧
              (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)),
          ((ab.1.divisors.card : ℝ) ^ 2 * (ab.2.divisors.card : ℝ) ^ 2 *
            (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2))) ≤
          C * (L ^ (-(1 / 4 : ℝ)) + (p : ℝ) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C₀, hC₀, hterm⟩ := term_bound
  obtain ⟨Cl, hCl, hlog⟩ := log_sq_bound
  obtain ⟨Cp, hCp⟩ := height_packing 1 2
  obtain ⟨P₁, hP₁⟩ := tame_rank_le_two s c₁ c₂ c₃ c₄ 4 hs hc hc' (by norm_num)
  set ρ : ℝ := (2 : ℝ) ^ (-(29 / 80 : ℝ))
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set Cs := |Cp| * Cl * C₀ * 2 * (1 - ρ)⁻¹
  refine ⟨Cs + C₀, max 5 P₁, fun p hpf hP j i hscale hi1 hi2 L hL => ?_⟩
  have hpp := hpf.out
  have hp5 : 5 ≤ p := le_trans (le_max_left _ _) hP
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
  have hjlog : c₁ * (p : ℝ) ^ s ≤ j * Real.log p := by
    have := hscale.1; rwa [Real.log_pow] at this
  have hjpos : (0 : ℝ) < j := by
    have : 0 < c₁ * (p : ℝ) ^ s := by have := hc.1; have := Real.rpow_pos_of_pos hp0 s; positivity
    by_contra h; push Not at h
    have : (j : ℝ) * Real.log p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hlogp.le
    linarith
  have hipos : (0 : ℝ) < i := lt_of_lt_of_le (by have := hc'.1; positivity) hi1
  have hi : 1 ≤ i := by exact_mod_cast hipos
  have hQ : 4 < (p : ℝ) ^ i := by
    calc (4 : ℝ) < 5 := by norm_num
      _ ≤ p := by exact_mod_cast hp5
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hp1 hi
  set SS := (Finset.Icc 1 (p ^ i) ×ˢ Finset.Icc 1 (p ^ i)).filter (fun ab : ℕ × ℕ =>
            Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧ L < (ab.1 * ab.2 : ℝ) ∧
              (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ))
  have hmem : ∀ x ∈ SS, 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ Nat.Coprime x.1 x.2 ∧ IsTame p i ((x.1 : ℚ) / x.2) ∧
      L < (x.1 * x.2 : ℝ) ∧ (x.1 * x.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ) := by
    intro x hx
    simp only [SS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    exact ⟨hx.1.1.1, hx.1.2.1, hx.2⟩
  have hf : ∀ x ∈ SS, ((x.1.divisors.card : ℝ) ^ 2 * (x.2.divisors.card : ℝ) ^ 2 *
      (1 + Real.log (x.1 * x.2)) / Real.sqrt (x.1 * x.2)) ≤ C₀ * ((x.1 * x.2 : ℕ) : ℝ) ^ (-(17 / 40 : ℝ)) :=
    fun x hx => hterm x.1 x.2 (hmem x hx).1 (hmem x hx).2.1
  -- the large part
  set Sb := SS.filter (fun x => ¬ ((x.1 * x.2 : ℝ) ≤ (p : ℝ) ^ 4))
  have hcardb : Sb.card ≤ p - 1 := by
    let ηf : ℕ × ℕ → (ZMod (p ^ i))ˣ := fun x =>
      if h : IsTame p i ((x.1 : ℚ) / x.2) then h.2.2.choose else 1
    have hηf : ∀ x ∈ Sb, ηf x ∈ Delta p i ∧ RankAux.Rep i ((x.1 : ℚ) / x.2) (ηf x) := by
      intro x hx
      have ht := (hmem x (Finset.mem_filter.mp hx).1).2.2.2.1
      simp only [ηf, dif_pos ht]
      exact ht.2.2.choose_spec
    have hD := card_Delta p i hi (delta_reduction_bijective p 1 i le_rfl hi)
    rw [← hD, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn ηf (fun x hx => by
      simpa using (hηf x hx).1) ?_
    intro x hx y hy hxy
    obtain ⟨hx1, hx2, hxc, -, -, hxQ⟩ := hmem x (Finset.mem_filter.mp hx).1
    obtain ⟨hy1, hy2, hyc, -, -, hyQ⟩ := hmem y (Finset.mem_filter.mp hy).1
    have he := eq_of_rep i hQ (hηf x hx).2 (hxy ▸ (hηf y hy).2)
      ((frac_height hx1 hx2 hxc).trans hxQ) ((frac_height hy1 hy2 hyc).trans hyQ)
    obtain ⟨h1, h2⟩ := frac_inj hx2 hy2 hxc hyc he
    exact Prod.ext h1 h2
  have hbig : ∑ x ∈ Sb, ((x.1.divisors.card : ℝ) ^ 2 * (x.2.divisors.card : ℝ) ^ 2 *
      (1 + Real.log (x.1 * x.2)) / Real.sqrt (x.1 * x.2)) ≤ C₀ * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hterm' : ∀ x ∈ Sb, ((x.1.divisors.card : ℝ) ^ 2 * (x.2.divisors.card : ℝ) ^ 2 *
        (1 + Real.log (x.1 * x.2)) / Real.sqrt (x.1 * x.2)) ≤ C₀ * (p : ℝ) ^ (-(17 / 10 : ℝ)) := by
      intro x hx
      refine (hf x (Finset.mem_filter.mp hx).1).trans ?_
      have hgt : (p : ℝ) ^ 4 < ((x.1 * x.2 : ℕ) : ℝ) := by
        have := (Finset.mem_filter.mp hx).2; push_cast; linarith [not_le.mp this]
      gcongr
      calc ((x.1 * x.2 : ℕ) : ℝ) ^ (-(17 / 40 : ℝ)) ≤ ((p : ℝ) ^ 4) ^ (-(17 / 40 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hgt.le (by norm_num)
        _ = (p : ℝ) ^ (-(17 / 10 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
    refine (Finset.sum_le_sum hterm').trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcb : (Sb.card : ℝ) ≤ p := by
      have : Sb.card ≤ p := hcardb.trans (Nat.sub_le _ _)
      exact_mod_cast this
    calc (Sb.card : ℝ) * (C₀ * (p : ℝ) ^ (-(17 / 10 : ℝ))) ≤ p * (C₀ * (p : ℝ) ^ (-(17 / 10 : ℝ))) := by
          gcongr
      _ = C₀ * (p : ℝ) ^ (-(7 / 10 : ℝ)) := by
          rw [show (p : ℝ) * (C₀ * (p : ℝ) ^ (-(17 / 10 : ℝ))) =
              C₀ * ((p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(17 / 10 : ℝ))) by rw [Real.rpow_one]; ring,
            ← Real.rpow_add hp0]; norm_num
      _ ≤ C₀ * (p : ℝ) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)) hC₀.le
  -- the small part, decomposed dyadically
  set Ssm := SS.filter (fun x => ((x.1 * x.2 : ℝ) ≤ (p : ℝ) ^ 4))
  set κ : ℕ × ℕ → ℕ := fun x => Nat.log 2 ⌊(x.1 * x.2 : ℝ) / L⌋₊
  set Kmax := Nat.log 2 (p ^ 4)
  have hL0 : 0 < L := by linarith
  have h4 : (p : ℝ) ^ (4 : ℝ) = (p : ℝ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hT4 : mulRank {r : ℚ | IsTame p i r ∧ ratHeight r ≤ (p : ℝ) ^ 4} ≤ 2 := by
    have := hP₁ p (le_trans (le_max_right _ _) hP) j i hscale hi1 hi2
    rwa [h4] at this
  have hblock : ∀ x ∈ Ssm, L * 2 ^ κ x ≤ (x.1 * x.2 : ℝ) ∧ (x.1 * x.2 : ℝ) < L * 2 ^ (κ x + 1) := by
    intro x hx
    have hLx := (hmem x (Finset.mem_filter.mp hx).1).2.2.2.2.1
    set n := ⌊(x.1 * x.2 : ℝ) / L⌋₊
    have hn1 : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hL0]; linarith)
    have h1 : 2 ^ κ x ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2 : n < 2 ^ (κ x + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hfl : (n : ℝ) ≤ (x.1 * x.2 : ℝ) / L := Nat.floor_le (by positivity)
    have hfl2 : (x.1 * x.2 : ℝ) / L < n + 1 := Nat.lt_floor_add_one _
    have h1' : ((2 : ℝ) ^ κ x) ≤ n := by exact_mod_cast h1
    have h2' : (n : ℝ) + 1 ≤ 2 ^ (κ x + 1) := by exact_mod_cast h2
    constructor
    · rw [le_div_iff₀ hL0] at hfl; nlinarith
    · rw [div_lt_iff₀ hL0] at hfl2; nlinarith
  have hmaps : ∀ x ∈ Ssm, κ x ∈ Finset.range (Kmax + 1) := by
    intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.log_mono_right
    apply Nat.floor_le_of_le
    have hx4 := (Finset.mem_filter.mp hx).2
    have hLx := (hmem x (Finset.mem_filter.mp hx).1).2.2.2.2.1
    calc (x.1 * x.2 : ℝ) / L ≤ (x.1 * x.2 : ℝ) := div_le_self (by positivity) hL
      _ ≤ (p : ℝ) ^ 4 := hx4
      _ = ((p ^ 4 : ℕ) : ℝ) := by push_cast; ring
  have hcount : ∀ k, ((Ssm.filter (fun x => κ x = k)).card : ℝ) ≤
      |Cp| * (Cl * (L * 2 ^ (k + 1)) ^ (1 / 16 : ℝ)) := by
    intro k
    set Bk := Ssm.filter (fun x => κ x = k)
    set Fr := Bk.image (fun x => (x.1 : ℚ) / x.2)
    have hBmem : ∀ x ∈ Bk, x ∈ SS ∧ (x.1 * x.2 : ℝ) ≤ (p : ℝ) ^ 4 ∧ κ x = k := by
      intro x hx
      simp only [Bk, Ssm, Finset.mem_filter] at hx
      exact ⟨hx.1.1, hx.1.2, hx.2⟩
    have hcardF : Bk.card = Fr.card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro x hx y hy hxy
      obtain ⟨hx1, hx2, hxc, -⟩ := hmem x (hBmem x hx).1
      obtain ⟨hy1, hy2, hyc, -⟩ := hmem y (hBmem y hy).1
      obtain ⟨h1, h2⟩ := frac_inj hx2 hy2 hxc hyc hxy
      exact Prod.ext h1 h2
    have hY : (1 : ℝ) ≤ L * 2 ^ (k + 1) := by
      have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hFr : (Fr.card : ℝ) ≤ Cp * (1 + Real.log (L * 2 ^ (k + 1))) ^ 2 := by
      apply hCp ℚ (by simp)
      · intro h0
        obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h0
        have hx1 := (hmem x (hBmem x hx).1).1
        have hx2 := (hmem x (hBmem x hx).1).2.1
        have : (x.1 : ℚ) / x.2 ≠ 0 := div_ne_zero (by exact_mod_cast (by omega : x.1 ≠ 0))
          (by exact_mod_cast (by omega : x.2 ≠ 0))
        exact this hx0
      · refine le_trans (mulRank_mono ?_ ((finite_height_le ((p : ℝ) ^ 4)).subset
          (fun _ hr => hr.2 : {r : ℚ | IsTame p i r ∧ ratHeight r ≤ (p : ℝ) ^ 4} ⊆
            {r : ℚ | ratHeight r ≤ (p : ℝ) ^ 4}))) hT4
        intro r hr
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hx1, hx2, hxc, hxt, -, -⟩ := hmem x (hBmem x hx).1
        exact ⟨hxt, (frac_height hx1 hx2 hxc).trans (hBmem x hx).2.1⟩
      · exact Real.log_nonneg hY
      · intro r hr
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hx1, hx2, hxc, -⟩ := hmem x (hBmem x hx).1
        rw [absLogHeight_rat]
        apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_ratHeight _))
        refine (frac_height hx1 hx2 hxc).trans ?_
        have := (hblock x (Finset.mem_filter.mp hx).1).2
        rw [(hBmem x hx).2.2] at this
        exact this.le
    rw [hcardF]
    refine hFr.trans ?_
    calc Cp * (1 + Real.log (L * 2 ^ (k + 1))) ^ 2 ≤ |Cp| * (1 + Real.log (L * 2 ^ (k + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlog _ hY) (abs_nonneg _)
  set g : ℕ × ℕ → ℝ := fun x => (x.1.divisors.card : ℝ) ^ 2 * (x.2.divisors.card : ℝ) ^ 2 *
      (1 + Real.log (x.1 * x.2)) / Real.sqrt (x.1 * x.2)
  have hblk : ∀ k, ∑ x ∈ Ssm.filter (fun x => κ x = k), g x ≤
      |Cp| * Cl * C₀ * 2 * L ^ (-(1 / 4 : ℝ)) * ρ ^ k := by
    intro k
    have hLk : (0 : ℝ) < L * 2 ^ k := by positivity
    have hterm2 : ∀ x ∈ Ssm.filter (fun x => κ x = k), g x ≤ C₀ * (L * 2 ^ k) ^ (-(17 / 40 : ℝ)) := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hk := (Finset.mem_filter.mp hx).2
      have hle := (hblock x hxS).1
      rw [hk] at hle
      refine (hf x (Finset.mem_filter.mp hxS).1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hLk (by push_cast; exact hle) (by norm_num)) hC₀.le)
    refine (Finset.sum_le_sum hterm2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc := hcount k
    have hpow2 : (L * 2 ^ (k + 1)) ^ (1 / 16 : ℝ) ≤ 2 * (L * 2 ^ k) ^ (1 / 16 : ℝ) := by
      rw [pow_succ, ← mul_assoc, Real.mul_rpow hLk.le (by norm_num)]
      rw [mul_comm]
      gcongr
      calc (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hcomb : (L * 2 ^ k) ^ (1 / 16 : ℝ) * (L * 2 ^ k) ^ (-(17 / 40 : ℝ)) ≤
        L ^ (-(1 / 4 : ℝ)) * ρ ^ k := by
      rw [← Real.rpow_add hLk, Real.mul_rpow hL0.le (by positivity)]
      have e : ((2 : ℝ) ^ k) ^ (1 / 16 + -(17 / 40) : ℝ) = ρ ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
        norm_num; rfl
      rw [e]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
        (by positivity)
    calc ((Ssm.filter (fun x => κ x = k)).card : ℝ) * (C₀ * (L * 2 ^ k) ^ (-(17 / 40 : ℝ)))
        ≤ (|Cp| * (Cl * (2 * (L * 2 ^ k) ^ (1 / 16 : ℝ)))) * (C₀ * (L * 2 ^ k) ^ (-(17 / 40 : ℝ))) := by
          gcongr
          exact hc.trans (by gcongr)
      _ = |Cp| * Cl * C₀ * 2 * ((L * 2 ^ k) ^ (1 / 16 : ℝ) * (L * 2 ^ k) ^ (-(17 / 40 : ℝ))) := by ring
      _ ≤ |Cp| * Cl * C₀ * 2 * (L ^ (-(1 / 4 : ℝ)) * ρ ^ k) := by gcongr
      _ = _ := by ring
  have hsmall : ∑ x ∈ Ssm, g x ≤ Cs * L ^ (-(1 / 4 : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum fun k _ => hblk k).trans ?_
    rw [← Finset.mul_sum]
    have hgeo : ∑ k ∈ Finset.range (Kmax + 1), ρ ^ k ≤ (1 - ρ)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
      exact Summable.sum_le_tsum _ (fun k _ => by positivity) (summable_geometric_of_lt_one hρ0.le hρ1)
    calc |Cp| * Cl * C₀ * 2 * L ^ (-(1 / 4 : ℝ)) * ∑ k ∈ Finset.range (Kmax + 1), ρ ^ k
        ≤ |Cp| * Cl * C₀ * 2 * L ^ (-(1 / 4 : ℝ)) * (1 - ρ)⁻¹ := by gcongr
      _ = Cs * L ^ (-(1 / 4 : ℝ)) := by simp only [Cs]; ring
  have hsplit := Finset.sum_filter_add_sum_filter_not SS (fun x => ((x.1 * x.2 : ℝ) ≤ (p : ℝ) ^ 4)) g
  show ∑ x ∈ SS, g x ≤ _
  rw [← hsplit]
  have hLp : 0 ≤ L ^ (-(1 / 4 : ℝ)) := by positivity
  have hpp' : 0 ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hCs : 0 ≤ Cs := by simp only [Cs]; have := sub_pos.mpr hρ1; positivity
  calc ∑ x ∈ Ssm, g x + ∑ x ∈ Sb, g x ≤ Cs * L ^ (-(1 / 4 : ℝ)) + C₀ * (p : ℝ) ^ (-(1 / 4 : ℝ)) :=
        add_le_add hsmall hbig
    _ ≤ _ := by nlinarith

/-- §2: `λ_f(n) = a_n/√n`. -/
def lam {M : ℕ} [NeZero M] (F : Newform M 2) (n : ℕ) : ℂ := coeffF F n / Real.sqrt n

/-- **Deligne's bound** (cited input, not a challenge target): `|λ_f(n)| ≤ d(n)` for a newform
of weight 2 (the Ramanujan–Petersson conjecture, proved by Deligne). -/
theorem deligne_bound {M : ℕ} [NeZero M] (F : Newform M 2) (n : ℕ) (hn : 1 ≤ n) :
    ‖lam F n‖ ≤ (n.divisors.card : ℝ) := by
  sorry

namespace LineB

variable {M : ℕ} [NeZero M] (F : Newform M 2)

lemma lam_mul {m n : ℕ} (h : Nat.Coprime m n) : lam F (m * n) = lam F m * lam F n := by
  have hc := (Newform.toEigenform F).qExpansion_coeff_mul (Newform.toEigenform_qExpansion_coeff_one F) h
  simp only [Newform.toEigenform_toCuspForm] at hc
  unfold lam coeffF
  rw [hc]
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  ring

/-- the mean square of `λ_f` (from the Hecke bound `∑_{n<N}|a_n|² ≪ N²`) -/
lemma msq : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ y : ℝ, 0 ≤ y →
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖lam F n‖ ^ 2 ≤ C₀ * y := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods
    (k := 2) F.toCuspForm one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map M)
  have hC0 : 0 ≤ C := by
    have := hC 1
    simp at this
    nlinarith [norm_nonneg ((qExpansion 1 F.toCuspForm).coeff 0)]
  -- dyadic blocks `[2^K, 2^{K+1})`
  have hblock : ∀ K : ℕ, ∑ n ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), ‖lam F n‖ ^ 2 ≤ 4 * C * 2 ^ K := by
    intro K
    have hpos : (0 : ℝ) < 2 ^ K := by positivity
    calc ∑ n ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), ‖lam F n‖ ^ 2
        ≤ ∑ n ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), ‖coeffF F n‖ ^ 2 / 2 ^ K := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (2 : ℝ) ^ K ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
          have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hpos hn1
          unfold lam
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            div_pow, Real.sq_sqrt hn0.le]
          exact div_le_div_of_nonneg_left (by positivity) hpos hn1
      _ ≤ (∑ n ∈ Finset.range (2 ^ (K + 1)), ‖coeffF F n‖ ^ 2) / 2 ^ K := by
          rw [← Finset.sum_div]
          gcongr
          exact fun n hn => Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
      _ ≤ C * ((2 ^ (K + 1) : ℕ) : ℝ) ^ 2 / 2 ^ K := by
          gcongr
          exact_mod_cast hC (2 ^ (K + 1))
      _ = 4 * C * 2 ^ K := by
          push_cast
          rw [pow_succ]; field_simp; ring
  have hrange : ∀ K : ℕ, ∑ n ∈ Finset.range (2 ^ K), ‖lam F n‖ ^ 2 ≤ 4 * C * 2 ^ K := by
    intro K
    induction K with
    | zero => simp [lam]; linarith
    | succ K ih =>
      rw [← Finset.sum_range_add_sum_Ico _ (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K))]
      have := hblock K
      rw [show (2 : ℝ) ^ (K + 1) = 2 ^ K * 2 by ring]; linarith
  refine ⟨8 * C, by positivity, fun y hy => ?_⟩
  rcases lt_or_ge y 1 with hy1 | hy1
  · have : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    rw [this]; simp; positivity
  -- `2^K ≤ y < 2^{K+1}`
  set K := Nat.log 2 ⌊y⌋₊
  have hfl : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy1)
  have h1 : ⌊y⌋₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ K ≤ ⌊y⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have h2' : (2 : ℝ) ^ K ≤ y := le_trans (by exact_mod_cast h2) (Nat.floor_le hy)
  calc ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖lam F n‖ ^ 2 ≤ ∑ n ∈ Finset.range (2 ^ (K + 1)), ‖lam F n‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_range.mpr
          (lt_of_le_of_lt (Finset.mem_Icc.mp hn).2 h1)) fun _ _ _ => by positivity
    _ ≤ 4 * C * 2 ^ (K + 1) := hrange (K + 1)
    _ = 8 * C * 2 ^ K := by ring
    _ ≤ 8 * C * y := by gcongr


/-- splitting off the power of a prime -/
lemma split (p : ℕ) (hp : p.Prime) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (X : ℕ) :
    ∑ l ∈ Finset.Icc 1 X, f l ≤ ∑ k ∈ Finset.range (X + 1),
      ∑ l' ∈ (Finset.Icc 1 X).filter (fun l' => ¬ p ∣ l' ∧ p ^ k * l' ≤ X), f (p ^ k * l') := by
  set T := (Finset.range (X + 1) ×ˢ Finset.Icc 1 X).filter
    (fun y : ℕ × ℕ => ¬ p ∣ y.2 ∧ p ^ y.1 * y.2 ≤ X)
  set φ : ℕ → ℕ × ℕ := fun l => (l.factorization p, l / p ^ l.factorization p)
  have hspec : ∀ l, p ^ (φ l).1 * (φ l).2 = l := fun l => Nat.ordProj_mul_ordCompl_eq_self l p
  have hmaps : ∀ l ∈ Finset.Icc 1 X, φ l ∈ T := by
    intro l hl
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
    have hl0 : l ≠ 0 := by omega
    have hdvd : l / p ^ l.factorization p ∣ l := Nat.div_dvd_of_dvd (Nat.ordProj_dvd l p)
    have hpos : 0 < l / p ^ l.factorization p := Nat.pos_of_dvd_of_pos hdvd (by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd (by omega) hdvd).trans h2⟩⟩, ?_, ?_⟩
    · have h3 : p ^ l.factorization p ≤ l := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd l p)
      have h4 := Nat.lt_pow_self hp.one_lt (n := l.factorization p)
      show l.factorization p < X + 1
      omega
    · intro hd
      exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.coprime_ordCompl hp hl0) hd)
    · rw [hspec]; exact h2
  have hinj : ∀ l ∈ Finset.Icc 1 X, ∀ l' ∈ Finset.Icc 1 X, φ l = φ l' → l = l' :=
    fun l _ l' _ h => by rw [← hspec l, ← hspec l', h]
  calc ∑ l ∈ Finset.Icc 1 X, f l = ∑ l ∈ Finset.Icc 1 X, f (p ^ (φ l).1 * (φ l).2) :=
        Finset.sum_congr rfl fun l _ => by rw [hspec]
    _ = ∑ y ∈ (Finset.Icc 1 X).image φ, f (p ^ y.1 * y.2) :=
        (Finset.sum_image (f := fun y : ℕ × ℕ => f (p ^ y.1 * y.2)) hinj).symm
    _ ≤ ∑ y ∈ T, f (p ^ y.1 * y.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun _ _ _ => hf _
    _ = _ := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_filter]

/-- the local constant `∑_β (β+1)² p^{-β}` -/
noncomputable def Sloc (q : ℕ) : ℝ := ∑' β : ℕ, ((β : ℝ) + 1) ^ 2 * (1 / (q : ℝ)) ^ β

lemma summable_Sloc {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun β : ℕ => ((β : ℝ) + 1) ^ 2 * r ^ β) := by
  have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
    (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr)
  have h0 := summable_geometric_of_lt_one hr0 hr
  refine Summable.of_nonneg_of_le (fun β => by positivity) (fun β => ?_) ((h2.mul_left 2).add (h0.mul_left 2))
  have : ((β : ℝ) + 1) ^ 2 ≤ 2 * (β : ℝ) ^ 2 + 2 := by nlinarith [sq_nonneg ((β : ℝ) - 1)]
  have hr' : 0 ≤ r ^ β := pow_nonneg hr0 β
  show ((β : ℝ) + 1) ^ 2 * r ^ β ≤ 2 * ((β : ℝ) ^ 2 * r ^ β) + 2 * r ^ β
  nlinarith

/-- the local sums, partial -/
lemma loc_le (p : ℕ) (hp : p.Prime) (α : ℕ) (hα : 1 ≤ α) (B : ℕ) :
    ((α : ℝ) + 1) ^ 2 * ∑ β ∈ Finset.range B, ((β : ℝ) + 1) ^ 2 * (1 / (p : ℝ)) ^ β ≤
      ((α : ℝ) + 1) ^ 4 * (if p ∈ ({2, 3, 5} : Finset ℕ) then Sloc p else 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hα4 : ((α : ℝ) + 1) ^ 2 ≤ ((α : ℝ) + 1) ^ 4 := by
    have : (1 : ℝ) ≤ (α : ℝ) + 1 := by linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    exact pow_le_pow_right₀ this (by norm_num)
  split_ifs with h
  · have hs : ∑ β ∈ Finset.range B, ((β : ℝ) + 1) ^ 2 * (1 / (p : ℝ)) ^ β ≤ Sloc p :=
      (summable_Sloc hr0 hr1).sum_le_tsum _ fun β _ => by positivity
    have hS0 : 0 ≤ Sloc p := le_trans (by positivity) hs
    calc ((α : ℝ) + 1) ^ 2 * ∑ β ∈ Finset.range B, ((β : ℝ) + 1) ^ 2 * (1 / (p : ℝ)) ^ β
        ≤ ((α : ℝ) + 1) ^ 2 * Sloc p := by gcongr
      _ ≤ ((α : ℝ) + 1) ^ 4 * Sloc p := by gcongr
  · -- `p ≥ 7`
    have hp7 : (7 : ℝ) ≤ p := by
      have : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := by simp at h; tauto
      have : 7 ≤ p := by
        by_contra hlt
        push Not at hlt
        have h2 := hp.two_le
        interval_cases p <;> simp_all <;> norm_num at hp
      exact_mod_cast this
    have h4 : ∀ β : ℕ, ((β : ℝ) + 1) ^ 2 ≤ 4 ^ β := by
      intro β
      induction β with
      | zero => norm_num
      | succ n ih =>
        push_cast
        have : ((n : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
          nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have h4n : (0 : ℝ) ≤ 4 ^ n := by positivity
        calc ((n : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := this
          _ ≤ 4 * 4 ^ n := by linarith
          _ = 4 ^ (n + 1) := by ring
    have hq0 : (0 : ℝ) ≤ 4 / p := by positivity
    have hq1 : 4 / (p : ℝ) ≤ 4 / 7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp7
    have hgeo : ∑ β ∈ Finset.range B, (4 / (p : ℝ)) ^ β ≤ 7 / 3 := by
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := B) hq0 (by linarith)
      simp only [Finset.range_eq_Ico] at this ⊢
      refine this.trans ?_
      rw [pow_zero, div_le_iff₀ (by linarith)]
      linarith
    have hs : ∑ β ∈ Finset.range B, ((β : ℝ) + 1) ^ 2 * (1 / (p : ℝ)) ^ β ≤ 4 := by
      calc ∑ β ∈ Finset.range B, ((β : ℝ) + 1) ^ 2 * (1 / (p : ℝ)) ^ β
          ≤ ∑ β ∈ Finset.range B, (4 / (p : ℝ)) ^ β := by
            refine Finset.sum_le_sum fun β _ => ?_
            rw [div_pow, div_pow, one_pow, mul_one_div]
            exact div_le_div_of_nonneg_right (h4 β) (by positivity)
        _ ≤ 7 / 3 := hgeo
        _ ≤ 4 := by norm_num
    have hα2 : (4 : ℝ) ≤ ((α : ℝ) + 1) ^ 2 := by
      have : (2 : ℝ) ≤ (α : ℝ) + 1 := by have : (1 : ℝ) ≤ α := by exact_mod_cast hα
                                         linarith
      nlinarith
    rw [mul_one]
    calc ((α : ℝ) + 1) ^ 2 * ∑ β ∈ Finset.range B, ((β : ℝ) + 1) ^ 2 * (1 / (p : ℝ)) ^ β
        ≤ ((α : ℝ) + 1) ^ 2 * ((α : ℝ) + 1) ^ 2 := by gcongr; linarith
      _ = ((α : ℝ) + 1) ^ 4 := by ring


/-- the constant from the primes `2, 3, 5` -/
noncomputable def cfac (a : ℕ) : ℝ :=
  ∏ q ∈ ({2, 3, 5} : Finset ℕ), (if q ∣ a then Sloc q else 1)

lemma one_le_Sloc (q : ℕ) (hq : 2 ≤ q) : 1 ≤ Sloc q := by
  have hr0 : (0 : ℝ) ≤ 1 / q := by positivity
  have hr1 : 1 / (q : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < q by omega)
  have := (summable_Sloc hr0 hr1).sum_le_tsum (Finset.range 1) fun β _ => by positivity
  simpa [Sloc] using this

lemma cfac_nonneg (a : ℕ) : 0 ≤ cfac a := by
  unfold cfac
  refine Finset.prod_nonneg fun q hq => ?_
  have : 2 ≤ q := by simp at hq; omega
  split_ifs
  · exact le_trans zero_le_one (one_le_Sloc q this)
  · exact zero_le_one

lemma divisors_card_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p ^ k).divisors.card : ℝ) = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]; push_cast; ring

/-- **the mean square along multiples**: `∑_{l ≤ x} |λ(al)|² ≪ d(a)⁴ x` -/
lemma msq_mult (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hms : ∀ y : ℝ, 0 ≤ y → ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖lam F n‖ ^ 2 ≤ C₀ * y) (a : ℕ) (ha : 1 ≤ a) :
    ∀ x : ℝ, 0 ≤ x → ∑ l ∈ Finset.Icc 1 ⌊x⌋₊, ‖lam F (a * l)‖ ^ 2 ≤
      C₀ * (a.divisors.card : ℝ) ^ 4 * cfac a * x := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro x hx
  rcases eq_or_lt_of_le ha with rfl | ha2
  · simp only [one_mul, Nat.divisors_one, Finset.card_singleton, Nat.cast_one, one_pow, mul_one]
    have : cfac 1 = 1 := by
      unfold cfac; refine Finset.prod_eq_one fun q hq => ?_
      have : 2 ≤ q := by simp at hq; omega
      rw [if_neg (fun h => by have := Nat.le_of_dvd one_pos h; omega)]
    rw [this, mul_one]; exact hms x hx
  set p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  set α := a.factorization p
  set a' := a / p ^ α
  have ha0 : a ≠ 0 := by omega
  have hα : 1 ≤ α := (hp.dvd_iff_one_le_factorization ha0).mp (Nat.minFac_dvd a)
  have hdec : p ^ α * a' = a := Nat.ordProj_mul_ordCompl_eq_self a p
  have hpa' : ¬ p ∣ a' := fun h => hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.coprime_ordCompl hp ha0) h)
  have ha'1 : 1 ≤ a' := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hdec; omega)
  have ha'lt : a' < a := by
    rw [← hdec]
    have : 2 ≤ p ^ α := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    nlinarith
  have ih' := ih a' ha'lt ha'1
  have hcop : Nat.Coprime (p ^ α) a' := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa').pow_left α
  -- `d(a) = (α+1) d(a')`
  have hd : (a.divisors.card : ℝ) = ((α : ℝ) + 1) * a'.divisors.card := by
    rw [← hdec, Nat.Coprime.card_divisors_mul hcop]; push_cast
    rw [divisors_card_prime_pow hp α]
  -- `cfac a = c'(p) cfac a'`
  have hc : cfac a = (if p ∈ ({2, 3, 5} : Finset ℕ) then Sloc p else 1) * cfac a' := by
    unfold cfac
    have e : ∀ q ∈ ({2, 3, 5} : Finset ℕ), (if q ∣ a then Sloc q else 1) =
        (if p = q then Sloc q else 1) * (if q ∣ a' then Sloc q else 1) := by
      intro q hq
      have hqp : q.Prime := by simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num
      have hiff : q ∣ a ↔ q = p ∨ q ∣ a' := by
        rw [← hdec]
        constructor
        · intro h
          rcases (Nat.Prime.dvd_mul hqp).mp h with h' | h'
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow h'))
          · exact Or.inr h'
        · rintro (h | h)
          · rw [h]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
          · exact dvd_mul_of_dvd_right h _
      by_cases hqp' : q = p
      · subst hqp'
        rw [if_pos (hiff.mpr (Or.inl rfl)), if_pos rfl, if_neg hpa', mul_one]
      · rw [if_neg (Ne.symm hqp'), one_mul]
        by_cases hqa : q ∣ a'
        · rw [if_pos (hiff.mpr (Or.inr hqa)), if_pos hqa]
        · rw [if_neg (fun h => by rcases hiff.mp h with h | h <;> contradiction), if_neg hqa]
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_ite_eq]
  -- the main estimate
  set X := ⌊x⌋₊
  have hsplit := split p hp (fun l => ‖lam F (a * l)‖ ^ 2) (fun _ => by positivity) X
  refine hsplit.trans ?_
  have hterm : ∀ k ∈ Finset.range (X + 1),
      ∑ l' ∈ (Finset.Icc 1 X).filter (fun l' => ¬ p ∣ l' ∧ p ^ k * l' ≤ X),
        ‖lam F (a * (p ^ k * l'))‖ ^ 2 ≤
      ((α : ℝ) + 1) ^ 2 * (((k : ℝ) + 1) ^ 2 * (1 / (p : ℝ)) ^ k) *
        (C₀ * (a'.divisors.card : ℝ) ^ 4 * cfac a' * x) := by
    intro k _
    have hpk : (0 : ℝ) < (p : ℝ) ^ k := by have := hp.pos; positivity
    calc ∑ l' ∈ (Finset.Icc 1 X).filter (fun l' => ¬ p ∣ l' ∧ p ^ k * l' ≤ X),
          ‖lam F (a * (p ^ k * l'))‖ ^ 2
        ≤ ∑ l' ∈ (Finset.Icc 1 X).filter (fun l' => ¬ p ∣ l' ∧ p ^ k * l' ≤ X),
          ((α : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 * ‖lam F (a' * l')‖ ^ 2 := by
          refine Finset.sum_le_sum fun l' hl' => ?_
          obtain ⟨hl'1, hpl', -⟩ := Finset.mem_filter.mp hl'
          have hl'0 : 1 ≤ l' := (Finset.mem_Icc.mp hl'1).1
          have e : a * (p ^ k * l') = p ^ (α + k) * (a' * l') := by
            rw [← hdec, pow_add]; ring
          have hcop' : Nat.Coprime (p ^ (α + k)) (a' * l') :=
            ((Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => by
              rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
              · exact hpa' h'
              · exact hpl' h')).pow_left _
          rw [e, lam_mul F hcop', norm_mul, mul_pow]
          have hdl := deligne_bound F (p ^ (α + k)) (Nat.one_le_pow _ _ hp.pos)
          rw [divisors_card_prime_pow hp] at hdl
          have h1 : ‖lam F (p ^ (α + k))‖ ^ 2 ≤ ((α : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
            have h0 : (0 : ℝ) ≤ ((α + k : ℕ) : ℝ) + 1 := by positivity
            calc ‖lam F (p ^ (α + k))‖ ^ 2 ≤ (((α + k : ℕ) : ℝ) + 1) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hdl 2
              _ ≤ (((α : ℝ) + 1) * ((k : ℝ) + 1)) ^ 2 := by
                  gcongr; push_cast; nlinarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α),
                    (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
              _ = ((α : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 := by ring
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((α : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 *
          ∑ l' ∈ (Finset.Icc 1 X).filter (fun l' => ¬ p ∣ l' ∧ p ^ k * l' ≤ X),
            ‖lam F (a' * l')‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ((α : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 *
          ∑ l' ∈ Finset.Icc 1 ⌊x / (p : ℝ) ^ k⌋₊, ‖lam F (a' * l')‖ ^ 2 := by
          gcongr
          intro l' hl'
          obtain ⟨hl'1, -, hle⟩ := Finset.mem_filter.mp hl'
          refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl'1).1, Nat.le_floor ?_⟩
          rw [le_div_iff₀ hpk]
          have : ((p ^ k * l' : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast hle) (Nat.floor_le hx)
          push_cast at this; linarith
      _ ≤ ((α : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 *
          (C₀ * (a'.divisors.card : ℝ) ^ 4 * cfac a' * (x / (p : ℝ) ^ k)) := by
          gcongr
          exact ih' _ (by positivity)
      _ = ((α : ℝ) + 1) ^ 2 * (((k : ℝ) + 1) ^ 2 * (1 / (p : ℝ)) ^ k) *
          (C₀ * (a'.divisors.card : ℝ) ^ 4 * cfac a' * x) := by
          rw [one_div_pow]; field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hloc := loc_le p hp α hα (X + 1)
  have hK : 0 ≤ C₀ * (a'.divisors.card : ℝ) ^ 4 * cfac a' * x := by
    have := cfac_nonneg a'; positivity
  calc ((α : ℝ) + 1) ^ 2 * (∑ k ∈ Finset.range (X + 1), ((k : ℝ) + 1) ^ 2 * (1 / (p : ℝ)) ^ k) *
        (C₀ * (a'.divisors.card : ℝ) ^ 4 * cfac a' * x)
      ≤ ((α : ℝ) + 1) ^ 4 * (if p ∈ ({2, 3, 5} : Finset ℕ) then Sloc p else 1) *
        (C₀ * (a'.divisors.card : ℝ) ^ 4 * cfac a' * x) := mul_le_mul_of_nonneg_right hloc hK
    _ = C₀ * (a.divisors.card : ℝ) ^ 4 * cfac a * x := by rw [hd, hc]; ring


lemma cfac_le (a : ℕ) : cfac a ≤ Sloc 2 * Sloc 3 * Sloc 5 := by
  unfold cfac
  simp only [Finset.prod_insert (show (2 : ℕ) ∉ ({3, 5} : Finset ℕ) by decide),
    Finset.prod_insert (show (3 : ℕ) ∉ ({5} : Finset ℕ) by decide), Finset.prod_singleton]
  have h2 := one_le_Sloc 2 le_rfl
  have h3 := one_le_Sloc 3 (by norm_num)
  have h5 := one_le_Sloc 5 (by norm_num)
  have e : ∀ q : ℕ, 1 ≤ Sloc q → (if q ∣ a then Sloc q else 1) ≤ Sloc q := fun q h => by
    split_ifs <;> linarith
  have f : ∀ q : ℕ, 1 ≤ Sloc q → 0 ≤ (if q ∣ a then Sloc q else 1) := fun q h => by
    split_ifs <;> linarith
  calc (if 2 ∣ a then Sloc 2 else 1) * ((if 3 ∣ a then Sloc 3 else 1) * (if 5 ∣ a then Sloc 5 else 1))
      ≤ Sloc 2 * (Sloc 3 * Sloc 5) :=
        mul_le_mul (e 2 h2) (mul_le_mul (e 3 h3) (e 5 h5) (f 5 h5) (by linarith))
          (mul_nonneg (f 3 h3) (f 5 h5)) (by linarith)
    _ = Sloc 2 * Sloc 3 * Sloc 5 := by ring

/-- **(line)** from Deligne's bound and the mean square -/
lemma line_of : ∃ C : ℝ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        C * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)) := by
  obtain ⟨C₀, hC₀, hms⟩ := msq F
  set cs := Sloc 2 * Sloc 3 * Sloc 5
  have hcs : 0 ≤ cs := by
    have := one_le_Sloc 2 le_rfl; have := one_le_Sloc 3 (by norm_num)
    have := one_le_Sloc 5 (by norm_num); positivity
  set K₀ := C₀ * cs
  have hK₀ : 0 ≤ K₀ := by positivity
  have hmm : ∀ a : ℕ, 1 ≤ a → ∀ y : ℝ, 0 ≤ y →
      ∑ l ∈ Finset.Icc 1 ⌊y⌋₊, ‖lam F (a * l)‖ ^ 2 ≤ K₀ * (a.divisors.card : ℝ) ^ 4 * y := by
    intro a ha y hy
    refine (msq_mult F C₀ hC₀ hms a ha y hy).trans ?_
    have h1 := cfac_le a
    have h2 := cfac_nonneg a
    simp only [K₀]
    have : 0 ≤ C₀ * (a.divisors.card : ℝ) ^ 4 * y := by positivity
    nlinarith
  refine ⟨4 * K₀, fun a b ha hb H H' hH hHH => ?_⟩
  set da := (a.divisors.card : ℝ)
  set db := (b.divisors.card : ℝ)
  have hda : 0 ≤ da := Nat.cast_nonneg _
  have hdb : 0 ≤ db := Nat.cast_nonneg _
  have hH0 : 0 < H := by linarith
  -- the block bound
  have hblock : ∀ Y : ℝ, 0 ≤ Y →
      ∑ l ∈ Finset.Icc 1 ⌊Y⌋₊, ‖lam F (a * l)‖ * ‖lam F (b * l)‖ ≤ K₀ * da ^ 2 * db ^ 2 * Y := by
    intro Y hY
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 ⌊Y⌋₊)
      (fun l => ‖lam F (a * l)‖) (fun l => ‖lam F (b * l)‖)
    have h1 := hmm a ha Y hY
    have h2 := hmm b hb Y hY
    have hS0 : 0 ≤ ∑ l ∈ Finset.Icc 1 ⌊Y⌋₊, ‖lam F (a * l)‖ * ‖lam F (b * l)‖ :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hR0 : 0 ≤ K₀ * da ^ 2 * db ^ 2 * Y := by positivity
    refine (pow_le_pow_iff_left₀ hS0 hR0 two_ne_zero).mp ?_
    refine hcs2.trans ?_
    calc (∑ l ∈ Finset.Icc 1 ⌊Y⌋₊, ‖lam F (a * l)‖ ^ 2) * ∑ l ∈ Finset.Icc 1 ⌊Y⌋₊, ‖lam F (b * l)‖ ^ 2
        ≤ (K₀ * da ^ 4 * Y) * (K₀ * db ^ 4 * Y) :=
          mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (K₀ * da ^ 2 * db ^ 2 * Y) ^ 2 := by ring
  -- dyadic fibers
  set S := (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ))
  set K := Nat.log 2 ⌊H' / H⌋₊
  set key : ℕ → ℕ := fun l => Nat.log 2 ⌊(l : ℝ) / H⌋₊
  have hmaps : ∀ l ∈ S, key l ∈ Finset.range (K + 1) := by
    intro l hl
    obtain ⟨hl1, hHl⟩ := Finset.mem_filter.mp hl
    have hlH' : (l : ℝ) ≤ H' := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hl1).2)
      (Nat.floor_le (by linarith))
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_le_floor ?_)))
    exact div_le_div_of_nonneg_right hlH' hH0.le
  have hfib : ∀ k ∈ Finset.range (K + 1),
      ∑ l ∈ S.filter (fun l => key l = k), ‖lam F (a * l) * lam F (b * l)‖ / l ≤
        2 * K₀ * da ^ 2 * db ^ 2 := by
    intro k _
    have h2k : (0 : ℝ) < 2 ^ k * H := by positivity
    have hlow : ∀ l ∈ S.filter (fun l => key l = k), 2 ^ k * H ≤ (l : ℝ) ∧
        (l : ℝ) ≤ 2 ^ (k + 1) * H := by
      intro l hl
      obtain ⟨hlS, hk⟩ := Finset.mem_filter.mp hl
      obtain ⟨-, hHl⟩ := Finset.mem_filter.mp hlS
      have hq : 1 ≤ (l : ℝ) / H := by rw [le_div_iff₀ hH0]; linarith
      have hfl : 1 ≤ ⌊(l : ℝ) / H⌋₊ := Nat.le_floor (by exact_mod_cast hq)
      have h1 : 2 ^ k ≤ ⌊(l : ℝ) / H⌋₊ := by
        rw [← hk]; exact Nat.pow_log_le_self 2 (by omega)
      have h2 : ⌊(l : ℝ) / H⌋₊ < 2 ^ (k + 1) := by
        rw [← hk]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      constructor
      · have : (2 : ℝ) ^ k ≤ (l : ℝ) / H :=
          le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
        rwa [le_div_iff₀ hH0] at this
      · have h3 : (l : ℝ) / H < ⌊(l : ℝ) / H⌋₊ + 1 := Nat.lt_floor_add_one _
        have h4 : ((⌊(l : ℝ) / H⌋₊ : ℕ) : ℝ) + 1 ≤ 2 ^ (k + 1) := by exact_mod_cast h2
        have : (l : ℝ) / H ≤ 2 ^ (k + 1) := by linarith
        rwa [div_le_iff₀ hH0] at this
    calc ∑ l ∈ S.filter (fun l => key l = k), ‖lam F (a * l) * lam F (b * l)‖ / l
        ≤ ∑ l ∈ S.filter (fun l => key l = k), ‖lam F (a * l)‖ * ‖lam F (b * l)‖ / (2 ^ k * H) := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [norm_mul]
          exact div_le_div_of_nonneg_left (by positivity) h2k (hlow l hl).1
      _ = (∑ l ∈ S.filter (fun l => key l = k), ‖lam F (a * l)‖ * ‖lam F (b * l)‖) / (2 ^ k * H) := by
          rw [Finset.sum_div]
      _ ≤ (∑ l ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ (k + 1) * H⌋₊, ‖lam F (a * l)‖ * ‖lam F (b * l)‖) /
          (2 ^ k * H) := by
          gcongr
          intro l hl
          obtain ⟨hlS, -⟩ := Finset.mem_filter.mp hl
          obtain ⟨hl1, -⟩ := Finset.mem_filter.mp hlS
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl1).1, Nat.le_floor (hlow l hl).2⟩
      _ ≤ (K₀ * da ^ 2 * db ^ 2 * (2 ^ (k + 1) * H)) / (2 ^ k * H) := by
          gcongr; exact hblock _ (by positivity)
      _ = 2 * K₀ * da ^ 2 * db ^ 2 := by field_simp; ring
  have hK : (K : ℝ) ≤ 2 * Real.log (H' / H) := by
    have hq : 1 ≤ H' / H := by rw [le_div_iff₀ hH0]; linarith
    have hfl : 1 ≤ ⌊H' / H⌋₊ := Nat.le_floor (by exact_mod_cast hq)
    have h1 : 2 ^ K ≤ ⌊H' / H⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2 : ℝ) ^ K ≤ H' / H := le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
    have h3 : (K : ℝ) * Real.log 2 ≤ Real.log (H' / H) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
    have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h5 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  calc ∑ l ∈ S, ‖lam F (a * l) * lam F (b * l)‖ / l
      = ∑ k ∈ Finset.range (K + 1), ∑ l ∈ S.filter (fun l => key l = k),
          ‖lam F (a * l) * lam F (b * l)‖ / l := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ Finset.range (K + 1), 2 * K₀ * da ^ 2 * db ^ 2 := Finset.sum_le_sum hfib
    _ = ((K : ℝ) + 1) * (2 * K₀ * da ^ 2 * db ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 * Real.log (H' / H) + 1) * (2 * K₀ * da ^ 2 * db ^ 2) := by gcongr
    _ ≤ 4 * K₀ * da ^ 2 * db ^ 2 * (1 + Real.log (H' / H)) := by
        have hlg : 0 ≤ Real.log (H' / H) :=
          Real.log_nonneg (by rw [le_div_iff₀ hH0]; linarith)
        have : 0 ≤ K₀ * da ^ 2 * db ^ 2 := by positivity
        nlinarith

end LineB

/-- §2, (line): for positive `a, b` and `1 ≤ H ≤ H'`,
`∑_{H ≤ l ≤ H'} |λ_f(al) λ_f(bl)|/l ≪ d(a)² d(b)² (1 + log(H'/H))`. -/
theorem line_bound (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) :
    ∃ C : ℝ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        C * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)) :=
  LineB.line_of F

/-- §2: the Euclidean length of a shortest nonzero vector of a lattice `Λ ⊆ ℤ²`. -/
def shortestLength (Λ : AddSubgroup (ℤ × ℤ)) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ Λ, v ≠ 0 ∧ r = Real.sqrt ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)}

/-- §2: the number of points of `Λ` in the rectangle `[y₁, y₁+U₁] × [y₂, y₂+U₂]`. -/
def rectCount (Λ : AddSubgroup (ℤ × ℤ)) (y₁ y₂ U₁ U₂ : ℝ) : ℕ :=
  Set.ncard {v : ℤ × ℤ | v ∈ Λ ∧ y₁ ≤ v.1 ∧ (v.1 : ℝ) ≤ y₁ + U₁ ∧ y₂ ≤ v.2 ∧
    (v.2 : ℝ) ≤ y₂ + U₂}

namespace LatAux

/-- `det(u, x)` -/
def det2 (u x : ℤ × ℤ) : ℤ := u.1 * x.2 - u.2 * x.1

lemma det2_sub (u x y : ℤ × ℤ) : det2 u (x - y) = det2 u x - det2 u y := by
  simp [det2]; ring

lemma det2_add (u x y : ℤ × ℤ) : det2 u (x + y) = det2 u x + det2 u y := by
  simp [det2]; ring

lemma det2_zsmul (u x : ℤ × ℤ) (n : ℤ) : det2 u (n • x) = n * det2 u x := by
  simp [det2]; ring

lemma det2_self (u : ℤ × ℤ) : det2 u u = 0 := by simp [det2]; ring

lemma det2_neg (u x : ℤ × ℤ) : det2 u (-x) = - det2 u x := by simp [det2]; ring

variable (Λ : AddSubgroup (ℤ × ℤ))

/-- vectors parallel to `u` inside `Λ` are integer multiples of `u` -/
def Prim (u : ℤ × ℤ) : Prop := ∀ x ∈ Λ, det2 u x = 0 → ∃ n : ℤ, x = n • u

/-- the parallel vector `x` is a rational multiple of `u` -/
lemma exists_rat_of_det_zero {u x : ℤ × ℤ} (hu : u ≠ 0) (h : det2 u x = 0) :
    ∃ t : ℚ, (x.1 : ℚ) = t * u.1 ∧ (x.2 : ℚ) = t * u.2 := by
  unfold det2 at h
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
    have hx1 : x.1 = 0 := by
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h2
    refine ⟨x.2 / u.2, by simp [hx1, h1], ?_⟩
    field_simp
  · refine ⟨x.1 / u.1, by field_simp, ?_⟩
    have : (u.1 : ℚ) * x.2 = u.2 * x.1 := by exact_mod_cast sub_eq_zero.mp h
    field_simp
    linarith

/-- if no lattice vector is a proper fraction of `u`, then `u` is primitive -/
lemma prim_of_noFrac {u : ℤ × ℤ} (hu : u ≠ 0) (huΛ : u ∈ Λ)
    (hfrac : ∀ y ∈ Λ, ∀ f : ℚ, 0 < f → f < 1 → (y.1 : ℚ) = f * u.1 → (y.2 : ℚ) = f * u.2 → False) :
    Prim Λ u := by
  intro x hx h0
  obtain ⟨t, ht1, ht2⟩ := exists_rat_of_det_zero hu h0
  set y := x - ⌊t⌋ • u
  have hy : y ∈ Λ := Λ.sub_mem hx (Λ.zsmul_mem huΛ _)
  set f := t - ⌊t⌋
  have hf0 : 0 ≤ f := Int.fract_nonneg t
  have hf1 : f < 1 := Int.fract_lt_one t
  have hy1 : (y.1 : ℚ) = f * u.1 := by
    simp only [y, f, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; push_cast; rw [ht1]; ring
  have hy2 : (y.2 : ℚ) = f * u.2 := by
    simp only [y, f, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; push_cast; rw [ht2]; ring
  rcases hf0.lt_or_eq with hpos | hzero
  · exact (hfrac y hy f hpos hf1 hy1 hy2).elim
  · refine ⟨⌊t⌋, ?_⟩
    have e1 : (y.1 : ℚ) = 0 := by rw [hy1, ← hzero, zero_mul]
    have e2 : (y.2 : ℚ) = 0 := by rw [hy2, ← hzero, zero_mul]
    have : y = 0 := Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
    exact sub_eq_zero.mp this

lemma exists_det_pos [Λ.FiniteIndex] {u : ℤ × ℤ} (hu : u ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ x ∈ Λ, det2 u x = n := by
  set D := Λ.index
  have hD : 0 < D := Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero)
  have h1 : D • ((0 : ℤ), (1 : ℤ)) ∈ Λ := Λ.nsmul_index_mem _
  have h2 : D • ((1 : ℤ), (0 : ℤ)) ∈ Λ := Λ.nsmul_index_mem _
  have e1 : det2 u (D • ((0 : ℤ), (1 : ℤ))) = D * u.1 := by simp [det2]; ring
  have e2 : det2 u (D • ((1 : ℤ), (0 : ℤ))) = -(D * u.2) := by simp [det2]; ring
  have key : ∀ x ∈ Λ, det2 u x ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ x ∈ Λ, det2 u x = n := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(det2 u (-x)).toNat, ?_, -x, Λ.neg_mem hx, ?_⟩
      · rw [det2_neg]; omega
      · rw [det2_neg]; omega
    · exact ⟨(det2 u x).toNat, by omega, x, hx, by omega⟩
  by_cases h : u.1 = 0
  · have hu2 : u.2 ≠ 0 := fun h' => hu (Prod.ext h h')
    exact key _ h2 (by rw [e2]; simp [hu2, hD.ne'])
  · exact key _ h1 (by rw [e1]; simp [h, hD.ne'])

/-- the line structure along a primitive vector -/
lemma line_structure [Λ.FiniteIndex] {u : ℤ × ℤ} (hu : u ≠ 0) (huΛ : u ∈ Λ) (hprim : Prim Λ u) :
    (∀ x ∈ Λ, (Λ.index : ℤ) ∣ det2 u x) ∧ ∃ w ∈ Λ, det2 u w = Λ.index := by
  have hex := exists_det_pos Λ hu
  set g := Nat.find hex
  obtain ⟨hg0, w, hw, hwg⟩ := Nat.find_spec hex
  have hdvd : ∀ x ∈ Λ, (g : ℤ) ∣ det2 u x := by
    intro x hx
    set r := det2 u x % g
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hg0.ne')
    have hrg : r < g := Int.emod_lt_of_pos _ (by exact_mod_cast hg0)
    have hx' : x - (det2 u x / g) • w ∈ Λ := Λ.sub_mem hx (Λ.zsmul_mem hw _)
    have hdet : det2 u (x - (det2 u x / g) • w) = r := by
      rw [det2_sub, det2_zsmul, hwg]; simp only [r, Int.emod_def]; ring
    by_contra hnd
    have hr : 0 < r := by
      rcases hr0.lt_or_eq with h | h
      · exact h
      · exact absurd (Int.dvd_of_emod_eq_zero h.symm) hnd
    have := Nat.find_min hex (show r.toNat < g by omega)
    exact this ⟨by omega, _, hx', by rw [hdet]; omega⟩
  -- the basis `(u, w)` of `Λ`
  let v' : Λ := ⟨u, huΛ⟩
  let w' : Λ := ⟨w, hw⟩
  have hli : LinearIndependent ℤ ![v', w'] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : s • u + t • w = 0 := by
      have := congrArg Subtype.val hst; simpa [v', w'] using this
    have h2 := congrArg (det2 u) h1
    rw [det2_add, det2_zsmul, det2_zsmul, det2_self, hwg] at h2
    simp only [mul_zero, zero_add, det2, Prod.fst_zero, Prod.snd_zero, sub_self] at h2
    have ht : t = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h (by exact_mod_cast hg0.ne')
    subst ht
    rw [zero_smul, add_zero] at h1
    exact ⟨(smul_eq_zero.mp h1).resolve_right hu, rfl⟩
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range ![v', w']) := by
    rintro ⟨x, hx⟩ -
    obtain ⟨k, hk⟩ := hdvd x hx
    have hpar : det2 u (x - k • w) = 0 := by rw [det2_sub, det2_zsmul, hwg, hk]; ring
    obtain ⟨n, hn⟩ := hprim _ (Λ.sub_mem hx (Λ.zsmul_mem hw _)) hpar
    have hxe : (⟨x, hx⟩ : Λ) = n • v' + k • w' := by
      apply Subtype.ext
      simp only [v', w', AddSubgroup.coe_add, AddSubgroup.coe_zsmul]; rw [← hn]; abel
    rw [hxe]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let bN : Module.Basis (Fin 2) ℤ Λ := Module.Basis.mk hli hsp
  have hidx := AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ) Λ bN
  have hdet : (Module.Basis.finTwoProd ℤ).det (fun i => (bN i : ℤ × ℤ)) = det2 u w := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [bN, v', w', Module.Basis.toMatrix_apply, det2]
    ring
  rw [hdet, hwg] at hidx
  have hgD : g = Λ.index := by rw [hidx, Int.natAbs_natCast]
  rw [← hgD]
  exact ⟨hdvd, w, hw, hwg⟩

/-- squared Euclidean norm -/
def nrm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + x.2 ^ 2

/-- dot product -/
def dot (x y : ℤ × ℤ) : ℤ := x.1 * y.1 + x.2 * y.2

lemma nrm_nonneg (x : ℤ × ℤ) : 0 ≤ nrm x := by unfold nrm; positivity

lemma nrm_pos {x : ℤ × ℤ} (hx : x ≠ 0) : 1 ≤ nrm x := by
  unfold nrm
  by_contra h
  push Not at h
  have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  exact hx (Prod.ext h1 h2)

lemma exists_shortest [Λ.FiniteIndex] :
    ∃ v ∈ Λ, v ≠ 0 ∧ ∀ x ∈ Λ, x ≠ 0 → nrm v ≤ nrm x := by
  have hD : Λ.index ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have h1 : Λ.index • ((1 : ℤ), (0 : ℤ)) ∈ Λ := Λ.nsmul_index_mem _
  have hne : Λ.index • ((1 : ℤ), (0 : ℤ)) ≠ 0 := by
    intro h; have := congrArg Prod.fst h; simp [hD] at this
  have hex : ∃ n : ℕ, ∃ x ∈ Λ, x ≠ 0 ∧ nrm x = n :=
    ⟨_, _, h1, hne, (Int.toNat_of_nonneg (nrm_nonneg _)).symm⟩
  obtain ⟨v, hv, hv0, hvn⟩ := Nat.find_spec hex
  refine ⟨v, hv, hv0, fun x hx hx0 => ?_⟩
  rw [hvn]
  have := Nat.find_min' hex ⟨x, hx, hx0, (Int.toNat_of_nonneg (nrm_nonneg x)).symm⟩
  have h2 := Int.toNat_of_nonneg (nrm_nonneg x)
  omega

lemma shortest_prim {v : ℤ × ℤ} (hv : v ∈ Λ) (hv0 : v ≠ 0)
    (hmin : ∀ x ∈ Λ, x ≠ 0 → nrm v ≤ nrm x) : Prim Λ v := by
  refine prim_of_noFrac Λ hv0 hv fun y hy f hf0 hf1 h1 h2 => ?_
  have hy0 : y ≠ 0 := by
    intro h
    rw [h] at h1 h2
    simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero] at h1 h2
    have a1 : (v.1 : ℚ) = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h
      · linarith
      · exact h
    have a2 : (v.2 : ℚ) = 0 := by
      rcases mul_eq_zero.mp h2.symm with h | h
      · linarith
      · exact h
    exact hv0 (Prod.ext (by exact_mod_cast a1) (by exact_mod_cast a2))
  have hle := hmin y hy hy0
  have hpos : (1 : ℚ) ≤ nrm v := by exact_mod_cast nrm_pos hv0
  have hle' : (nrm v : ℚ) ≤ nrm y := by exact_mod_cast hle
  unfold nrm at hle' hpos
  push_cast at hle' hpos
  rw [h1, h2] at hle'
  have : f ^ 2 < 1 := by nlinarith
  nlinarith

lemma shortestLength_eq {v : ℤ × ℤ} (hv : v ∈ Λ) (hv0 : v ≠ 0)
    (hmin : ∀ x ∈ Λ, x ≠ 0 → nrm v ≤ nrm x) :
    shortestLength Λ = Real.sqrt (nrm v) := by
  unfold shortestLength
  apply IsLeast.csInf_eq
  refine ⟨⟨v, hv, hv0, by simp [nrm]⟩, ?_⟩
  rintro r ⟨x, hx, hx0, rfl⟩
  apply Real.sqrt_le_sqrt
  have := hmin x hx hx0
  have : ((nrm v : ℤ) : ℝ) ≤ ((nrm x : ℤ) : ℝ) := by exact_mod_cast this
  simpa [nrm] using this

lemma lagrange (v w : ℤ × ℤ) : dot w v ^ 2 + det2 v w ^ 2 = nrm v * nrm w := by
  simp [dot, det2, nrm]; ring

/-- a reduced partner of the shortest vector -/
lemma exists_reduced [Λ.FiniteIndex] {v : ℤ × ℤ} (hv : v ∈ Λ) (hv0 : v ≠ 0)
    (hprim : Prim Λ v) :
    ∃ w ∈ Λ, det2 v w = Λ.index ∧ 2 * |dot w v| ≤ nrm v := by
  obtain ⟨-, w₀, hw₀, hdet⟩ := line_structure Λ hv0 hv hprim
  have hn : (0 : ℚ) < nrm v := by exact_mod_cast (nrm_pos hv0)
  set k : ℤ := round ((dot w₀ v : ℚ) / nrm v)
  refine ⟨w₀ - k • v, Λ.sub_mem hw₀ (Λ.zsmul_mem hv _), ?_, ?_⟩
  · rw [det2_sub, det2_zsmul, det2_self, hdet]; ring
  · have e : dot (w₀ - k • v) v = dot w₀ v - k * nrm v := by simp [dot, nrm]; ring
    rw [e]
    have hr := abs_sub_round ((dot w₀ v : ℚ) / nrm v)
    have : |((dot w₀ v - k * nrm v : ℤ) : ℚ)| ≤ (nrm v : ℚ) / 2 := by
      push_cast
      have e2 : (dot w₀ v : ℚ) - k * nrm v = ((dot w₀ v : ℚ) / nrm v - k) * nrm v := by
        field_simp
      rw [e2, abs_mul, abs_of_pos hn]
      calc |(dot w₀ v : ℚ) / nrm v - k| * nrm v ≤ 1 / 2 * nrm v := by gcongr
        _ = _ := by ring
    have : |((dot w₀ v - k * nrm v : ℤ) : ℚ)| * 2 ≤ (nrm v : ℚ) := by linarith
    rw [← Int.cast_abs] at this
    have : (2 * |dot w₀ v - k * nrm v| : ℚ) ≤ nrm v := by push_cast at this ⊢; linarith
    exact_mod_cast this

/-- the real bounds for a shortest vector and its reduced partner -/
lemma bounds [Λ.FiniteIndex] {v w : ℤ × ℤ} (hv : v ∈ Λ) (hv0 : v ≠ 0)
    (hmin : ∀ x ∈ Λ, x ≠ 0 → nrm v ≤ nrm x) (hw : w ∈ Λ) (hdet : det2 v w = Λ.index)
    (hred : 2 * |dot w v| ≤ nrm v) :
    let l := Real.sqrt (nrm v); let D : ℝ := Λ.index
    1 ≤ l ∧ l ≤ D ∧ l ^ 2 ≤ 2 * D ∧
      (|(v.1 : ℝ)| + |(v.2 : ℝ)| + |(w.1 : ℝ)| + |(w.2 : ℝ)|) ≤ 8 * D / l := by
  intro l D
  have hD0 : Λ.index ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hDpos : (0 : ℝ) < D := by simp only [D]; exact_mod_cast Nat.pos_of_ne_zero hD0
  have hnv : (1 : ℝ) ≤ (nrm v : ℝ) := by exact_mod_cast nrm_pos hv0
  have hl2 : l ^ 2 = nrm v := Real.sq_sqrt (by linarith)
  have hl1 : 1 ≤ l := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hnv
  have hl0 : 0 < l := by linarith
  -- `l ≤ D`
  have h1 : Λ.index • ((1 : ℤ), (0 : ℤ)) ∈ Λ := Λ.nsmul_index_mem _
  have hne : Λ.index • ((1 : ℤ), (0 : ℤ)) ≠ 0 := by
    intro h; have := congrArg Prod.fst h; simp [hD0] at this
  have hvD : (nrm v : ℝ) ≤ D ^ 2 := by
    have := hmin _ h1 hne
    have : (nrm v : ℝ) ≤ (nrm (Λ.index • ((1 : ℤ), (0 : ℤ))) : ℝ) := by exact_mod_cast this
    simpa [nrm, D] using this
  have hlD : l ≤ D := by
    have : l ^ 2 ≤ D ^ 2 := by rw [hl2]; exact hvD
    nlinarith
  -- Lagrange and Hermite
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hdet; simp [det2] at hdet; exact hD0 (by exact_mod_cast hdet.symm)
  have hlag := lagrange v w
  rw [hdet] at hlag
  have hlag' : ((dot w v : ℝ)) ^ 2 + D ^ 2 = (nrm v : ℝ) * nrm w := by
    simp only [D]; exact_mod_cast hlag
  have hred' : 2 * |(dot w v : ℝ)| ≤ nrm v := by
    have : ((2 * |dot w v| : ℤ) : ℝ) ≤ (nrm v : ℝ) := by exact_mod_cast hred
    push_cast at this; exact this
  have hdot2 : (dot w v : ℝ) ^ 2 ≤ (nrm v : ℝ) ^ 2 / 4 := by
    have := sq_abs (dot w v : ℝ)
    nlinarith [abs_nonneg (dot w v : ℝ)]
  have hwv : (nrm v : ℝ) ≤ nrm w := by exact_mod_cast hmin w hw hw0
  have hmul : (nrm v : ℝ) * nrm v ≤ (nrm v : ℝ) * nrm w :=
    mul_le_mul_of_nonneg_left hwv (by linarith)
  have hherm : (nrm v : ℝ) ≤ 2 * D := by
    have h3 : 3 * (nrm v : ℝ) ^ 2 ≤ 4 * D ^ 2 := by nlinarith
    nlinarith
  refine ⟨hl1, hlD, by rw [hl2]; exact hherm, ?_⟩
  -- coordinates
  have hnw : (nrm w : ℝ) ≤ (l / 2 + D / l) ^ 2 := by
    have hnv0 : (0 : ℝ) < nrm v := by linarith
    have h4 : (nrm w : ℝ) ≤ ((nrm v : ℝ) ^ 2 / 4 + D ^ 2) / nrm v := by
      rw [le_div_iff₀ hnv0]; nlinarith
    have h5 : ((nrm v : ℝ) ^ 2 / 4 + D ^ 2) / nrm v = l ^ 2 / 4 + D ^ 2 / l ^ 2 := by
      rw [hl2]; field_simp
    rw [h5] at h4
    refine h4.trans ?_
    have e : (l / 2 + D / l) ^ 2 = l ^ 2 / 4 + D + D ^ 2 / l ^ 2 := by field_simp; ring
    rw [e]; linarith
  have hcoord : ∀ x : ℤ × ℤ, |(x.1 : ℝ)| ≤ Real.sqrt (nrm x) ∧ |(x.2 : ℝ)| ≤ Real.sqrt (nrm x) := by
    intro x
    constructor
    · rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; simp [nrm]; positivity
    · rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; simp [nrm]; positivity
  have hwl : Real.sqrt (nrm w) ≤ l / 2 + D / l := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hnw
  have hlD2 : l ≤ 2 * D / l := by rw [le_div_iff₀ hl0]; nlinarith
  obtain ⟨a1, a2⟩ := hcoord v
  obtain ⟨b1, b2⟩ := hcoord w
  have : 8 * D / l = 3 * (2 * D / l) + 2 * (D / l) := by ring
  rw [this]
  linarith

/-- integers in a closed real interval -/
def Iset (α β : ℝ) : Set ℤ := {n : ℤ | α ≤ n ∧ (n : ℝ) ≤ β}

lemma Iset_eq (α β : ℝ) : Iset α β = ↑(Finset.Icc ⌈α⌉ ⌊β⌋) := by
  ext n; simp [Iset, Int.ceil_le, Int.le_floor]

lemma Iset_finite (α β : ℝ) : (Iset α β).Finite := by rw [Iset_eq]; exact Finset.finite_toSet _

lemma Iset_card (α β : ℝ) : ((Iset α β).ncard : ℝ) = max 0 ((⌊β⌋ + 1 - ⌈α⌉ : ℤ) : ℝ) := by
  rw [Iset_eq, Set.ncard_coe_finset, Int.card_Icc]
  rcases le_or_gt 0 (⌊β⌋ + 1 - ⌈α⌉) with h | h
  · rw [max_eq_right (by exact_mod_cast h)]
    have := Int.toNat_of_nonneg h
    rw [show (((⌊β⌋ + 1 - ⌈α⌉).toNat : ℕ) : ℝ) = (((⌊β⌋ + 1 - ⌈α⌉).toNat : ℤ) : ℝ) by norm_cast, this]
  · rw [max_eq_left (by exact_mod_cast h.le), Int.toNat_of_nonpos h.le]; simp

lemma Iset_card_le {α β : ℝ} (h : α ≤ β) : ((Iset α β).ncard : ℝ) ≤ β - α + 1 := by
  rw [Iset_card]
  apply max_le (by linarith)
  have h1 := Int.floor_le β
  have h2 := Int.le_ceil α
  push_cast; linarith

lemma Iset_card_ge (α β : ℝ) : max 0 (β - α - 1) ≤ ((Iset α β).ncard : ℝ) := by
  rw [Iset_card]
  apply max_le_max le_rfl
  have h1 := Int.lt_floor_add_one β
  have h2 := Int.ceil_lt_add_one α
  push_cast; linarith

/-- the integer points of a closed box -/
def Bset (α₁ β₁ α₂ β₂ : ℝ) : Set (ℤ × ℤ) :=
  {z | α₁ ≤ z.1 ∧ (z.1 : ℝ) ≤ β₁ ∧ α₂ ≤ z.2 ∧ (z.2 : ℝ) ≤ β₂}

lemma Bset_eq (α₁ β₁ α₂ β₂ : ℝ) : Bset α₁ β₁ α₂ β₂ = Iset α₁ β₁ ×ˢ Iset α₂ β₂ := by
  ext z; simp [Bset, Iset, and_assoc]

lemma Bset_finite (α₁ β₁ α₂ β₂ : ℝ) : (Bset α₁ β₁ α₂ β₂).Finite := by
  rw [Bset_eq]; exact (Iset_finite _ _).prod (Iset_finite _ _)

lemma Bset_card_le {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂) :
    ((Bset α₁ β₁ α₂ β₂).ncard : ℝ) ≤ (β₁ - α₁ + 1) * (β₂ - α₂ + 1) := by
  rw [Bset_eq, Set.ncard_prod]; push_cast
  exact mul_le_mul (Iset_card_le h1) (Iset_card_le h2) (by positivity) (by linarith)

lemma Bset_card_ge (α₁ β₁ α₂ β₂ : ℝ) :
    max 0 (β₁ - α₁ - 1) * max 0 (β₂ - α₂ - 1) ≤ ((Bset α₁ β₁ α₂ β₂).ncard : ℝ) := by
  rw [Bset_eq, Set.ncard_prod]; push_cast
  exact mul_le_mul (Iset_card_ge _ _) (Iset_card_ge _ _) (le_max_left _ _) (by positivity)

/-- the lattice part of `z` -/
noncomputable def xdec (v w z : ℤ × ℤ) : ℤ × ℤ := (det2 z w / Λ.index) • v + (det2 v z / Λ.index) • w

/-- the residue system -/
def Pset (v w : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {p | 0 ≤ det2 p w ∧ det2 p w < Λ.index ∧ 0 ≤ det2 v p ∧ det2 v p < Λ.index}

section Decomp
variable [Λ.FiniteIndex] {v w : ℤ × ℤ} (hv : v ∈ Λ) (hw : w ∈ Λ) (hv0 : v ≠ 0)
  (hprim : Prim Λ v) (hdet : det2 v w = Λ.index)
include hv hw hv0 hprim hdet

lemma index_pos' : (0 : ℤ) < Λ.index := by
  exact_mod_cast Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero (H := Λ))

lemma det2_comb_w (a b : ℤ) : det2 (a • v + b • w) w = a * Λ.index := by
  rw [← hdet]; simp [det2]; ring

lemma det2_v_comb (a b : ℤ) : det2 v (a • v + b • w) = b * Λ.index := by
  rw [← hdet]; simp [det2]; ring

lemma repr_of_mem {x : ℤ × ℤ} (hx : x ∈ Λ) : ∃ a b : ℤ, x = a • v + b • w := by
  obtain ⟨hdvd, -⟩ := line_structure Λ hv0 hv hprim
  obtain ⟨b, hb⟩ := hdvd x hx
  have hpar : det2 v (x - b • w) = 0 := by rw [det2_sub, det2_zsmul, hdet, hb]; ring
  obtain ⟨a, ha⟩ := hprim _ (Λ.sub_mem hx (Λ.zsmul_mem hw _)) hpar
  exact ⟨a, b, by rw [← ha]; abel⟩

omit [Λ.FiniteIndex] hv0 hprim hdet in
lemma xdec_mem (z : ℤ × ℤ) : xdec Λ v w z ∈ Λ :=
  Λ.add_mem (Λ.zsmul_mem hv _) (Λ.zsmul_mem hw _)

lemma xdec_add {x p : ℤ × ℤ} (hx : x ∈ Λ) (hp : p ∈ Pset Λ v w) :
    xdec Λ v w (x + p) = x := by
  obtain ⟨a, b, rfl⟩ := repr_of_mem Λ hv hw hv0 hprim hdet hx
  have hD := index_pos' Λ hv hw hv0 hprim hdet
  obtain ⟨p1, p2, p3, p4⟩ := hp
  have e1 : det2 (a • v + b • w + p) w = a * Λ.index + det2 p w := by
    have : det2 (a • v + b • w + p) w = det2 (a • v + b • w) w + det2 p w := by simp [det2]; ring
    rw [this, det2_comb_w Λ hv hw hv0 hprim hdet]
  have e2 : det2 v (a • v + b • w + p) = b * Λ.index + det2 v p := by
    rw [det2_add, det2_v_comb Λ hv hw hv0 hprim hdet]
  unfold xdec
  rw [e1, e2]
  have q1 : (a * Λ.index + det2 p w) / Λ.index = a := by
    rw [add_comm, Int.add_mul_ediv_right _ _ hD.ne', Int.ediv_eq_zero_of_lt p1 p2, zero_add]
  have q2 : (b * Λ.index + det2 v p) / Λ.index = b := by
    rw [add_comm, Int.add_mul_ediv_right _ _ hD.ne', Int.ediv_eq_zero_of_lt p3 p4, zero_add]
  rw [q1, q2]

lemma pdec_mem (z : ℤ × ℤ) : z - xdec Λ v w z ∈ Pset Λ v w := by
  have hD := index_pos' Λ hv hw hv0 hprim hdet
  have e1 : det2 (z - xdec Λ v w z) w = det2 z w % Λ.index := by
    have : det2 (z - xdec Λ v w z) w =
        det2 z w - det2 (xdec Λ v w z) w := by simp [det2]; ring
    rw [this, xdec, det2_comb_w Λ hv hw hv0 hprim hdet, Int.emod_def]; ring
  have e2 : det2 v (z - xdec Λ v w z) = det2 v z % Λ.index := by
    rw [det2_sub, xdec, det2_v_comb Λ hv hw hv0 hprim hdet, Int.emod_def]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact Int.emod_nonneg _ hD.ne'
  · rw [e1]; exact Int.emod_lt_of_pos _ hD
  · rw [e2]; exact Int.emod_nonneg _ hD.ne'
  · rw [e2]; exact Int.emod_lt_of_pos _ hD

lemma Pset_coord {p : ℤ × ℤ} (hp : p ∈ Pset Λ v w) :
    |(p.1 : ℝ)| ≤ |(v.1 : ℝ)| + |(w.1 : ℝ)| ∧ |(p.2 : ℝ)| ≤ |(v.2 : ℝ)| + |(w.2 : ℝ)| := by
  have hD := index_pos' Λ hv hw hv0 hprim hdet
  obtain ⟨p1, p2, p3, p4⟩ := hp
  have hDr : (0 : ℝ) < (Λ.index : ℤ) := by exact_mod_cast hD
  set c := det2 p w
  set d := det2 v p
  have cr0 : (0 : ℝ) ≤ c := by exact_mod_cast p1
  have cr1 : (c : ℝ) ≤ (Λ.index : ℤ) := by exact_mod_cast p2.le
  have dr0 : (0 : ℝ) ≤ d := by exact_mod_cast p3
  have dr1 : (d : ℝ) ≤ (Λ.index : ℤ) := by exact_mod_cast p4.le
  have cr : ((Λ.index : ℤ) : ℝ) * p.1 = c * v.1 + d * w.1 := by
    have : (Λ.index : ℤ) * p.1 = c * v.1 + d * w.1 := by
      rw [← hdet]; simp only [c, d, det2]; ring
    exact_mod_cast this
  have cr2 : ((Λ.index : ℤ) : ℝ) * p.2 = c * v.2 + d * w.2 := by
    have : (Λ.index : ℤ) * p.2 = c * v.2 + d * w.2 := by
      rw [← hdet]; simp only [c, d, det2]; ring
    exact_mod_cast this
  constructor
  · have h : ((Λ.index : ℤ) : ℝ) * |(p.1 : ℝ)| ≤ ((Λ.index : ℤ) : ℝ) * (|(v.1 : ℝ)| + |(w.1 : ℝ)|) := by
      rw [← abs_of_pos hDr, ← abs_mul, cr, abs_of_pos hDr]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg cr0, abs_of_nonneg dr0]
      nlinarith [abs_nonneg (v.1 : ℝ), abs_nonneg (w.1 : ℝ)]
    exact le_of_mul_le_mul_left h hDr
  · have h : ((Λ.index : ℤ) : ℝ) * |(p.2 : ℝ)| ≤ ((Λ.index : ℤ) : ℝ) * (|(v.2 : ℝ)| + |(w.2 : ℝ)|) := by
      rw [← abs_of_pos hDr, ← abs_mul, cr2, abs_of_pos hDr]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg cr0, abs_of_nonneg dr0]
      nlinarith [abs_nonneg (v.2 : ℝ), abs_nonneg (w.2 : ℝ)]
    exact le_of_mul_le_mul_left h hDr

lemma xdec_zero_add {p : ℤ × ℤ} (hp : p ∈ Pset Λ v w) : xdec Λ v w p = 0 := by
  have := xdec_add Λ hv hw hv0 hprim hdet (Λ.zero_mem) hp
  rwa [zero_add] at this

lemma Pset_card : (Pset Λ v w).ncard = Λ.index := by
  rw [← Nat.card_coe_set_eq, AddSubgroup.index]
  apply Nat.card_eq_of_bijective (fun p : Pset Λ v w => (QuotientAddGroup.mk (p : ℤ × ℤ) : (ℤ × ℤ) ⧸ Λ))
  constructor
  · rintro ⟨p, hp⟩ ⟨p', hp'⟩ h
    simp only at h
    rw [QuotientAddGroup.eq] at h
    set x := -p + p'
    have hx' : p' = x + p := by simp [x]
    have h1 := xdec_add Λ hv hw hv0 hprim hdet h hp
    rw [← hx', xdec_zero_add Λ hv hw hv0 hprim hdet hp'] at h1
    have : p' = p := by rw [hx', ← h1, zero_add]
    exact Subtype.ext this.symm
  · intro c
    induction c using QuotientAddGroup.induction_on with
    | H z =>
      refine ⟨⟨z - xdec Λ v w z, pdec_mem Λ hv hw hv0 hprim hdet z⟩, ?_⟩
      simp only
      rw [QuotientAddGroup.eq]
      have : -(z - xdec Λ v w z) + z = xdec Λ v w z := by abel
      rw [this]; exact xdec_mem Λ hv hw z

lemma Pset_finite : (Pset Λ v w).Finite := by
  have hD : Λ.index ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  by_contra h
  have := Set.Infinite.ncard h
  rw [Pset_card Λ hv hw hv0 hprim hdet] at this
  exact hD this

lemma count_eq {A : Set (ℤ × ℤ)} (hA : A ⊆ Λ) (hAf : A.Finite) :
    {z | xdec Λ v w z ∈ A}.ncard = A.ncard * Λ.index := by
  have himg : {z | xdec Λ v w z ∈ A} = (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1 + q.2) '' (A ×ˢ Pset Λ v w) := by
    ext z
    constructor
    · intro hz
      refine ⟨(xdec Λ v w z, z - xdec Λ v w z), ⟨hz, pdec_mem Λ hv hw hv0 hprim hdet z⟩, ?_⟩
      simp
    · rintro ⟨⟨x, q⟩, ⟨hx, hq⟩, rfl⟩
      show xdec Λ v w (x + q) ∈ A
      rw [xdec_add Λ hv hw hv0 hprim hdet (hA hx) hq]; exact hx
  rw [himg, Set.InjOn.ncard_image, Set.ncard_prod, Pset_card Λ hv hw hv0 hprim hdet]
  rintro ⟨x, q⟩ ⟨hx, hq⟩ ⟨x', q'⟩ ⟨hx', hq'⟩ h
  simp only at h
  have h1 := xdec_add Λ hv hw hv0 hprim hdet (hA hx) hq
  have h2 := xdec_add Λ hv hw hv0 hprim hdet (hA hx') hq'
  rw [h] at h1
  have hxx : x = x' := h1.symm.trans h2
  subst hxx
  simp only [Prod.mk.injEq, true_and]
  exact add_left_cancel h

end Decomp

end LatAux

namespace LatAux

/-- the rectangle set -/
def Aset (Λ : AddSubgroup (ℤ × ℤ)) (y₁ y₂ U₁ U₂ : ℝ) : Set (ℤ × ℤ) :=
  {v : ℤ × ℤ | v ∈ Λ ∧ y₁ ≤ v.1 ∧ (v.1 : ℝ) ≤ y₁ + U₁ ∧ y₂ ≤ v.2 ∧ (v.2 : ℝ) ≤ y₂ + U₂}

lemma Aset_finite (Λ : AddSubgroup (ℤ × ℤ)) (y₁ y₂ U₁ U₂ : ℝ) : (Aset Λ y₁ y₂ U₁ U₂).Finite :=
  (Bset_finite y₁ (y₁ + U₁) y₂ (y₂ + U₂)).subset fun x hx => hx.2

/-- Case B: a small rectangle meets at most three lines -/
lemma caseB (Λ : AddSubgroup (ℤ × ℤ)) [Λ.FiniteIndex] {v : ℤ × ℤ} (hv : v ∈ Λ) (hv0 : v ≠ 0)
    (hprim : Prim Λ v) (y₁ y₂ U₁ U₂ : ℝ) (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂)
    (hsmall : Real.sqrt (nrm v) * (U₁ + U₂) < 2 * Λ.index) :
    ((Aset Λ y₁ y₂ U₁ U₂).ncard : ℝ) ≤ 3 * (2 * (U₁ + U₂) / Real.sqrt (nrm v) + 1) := by
  set l := Real.sqrt (nrm v)
  have hnv : (1 : ℝ) ≤ (nrm v : ℝ) := by exact_mod_cast nrm_pos hv0
  have hl0 : 0 < l := Real.sqrt_pos.mpr (by linarith)
  have hl2 : l ^ 2 = nrm v := Real.sq_sqrt (by linarith)
  obtain ⟨hdvd, -⟩ := line_structure Λ hv0 hv hprim
  set A := Aset Λ y₁ y₂ U₁ U₂
  have hAf := Aset_finite Λ y₁ y₂ U₁ U₂
  set S := hAf.toFinset
  have hdiff : ∀ x ∈ A, ∀ x' ∈ A, |((x'.1 - x.1 : ℤ) : ℝ)| ≤ U₁ ∧ |((x'.2 - x.2 : ℤ) : ℝ)| ≤ U₂ := by
    rintro x ⟨-, a1, a2, a3, a4⟩ x' ⟨-, b1, b2, b3, b4⟩
    push_cast
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hcoordv : |(v.1 : ℝ)| ≤ l ∧ |(v.2 : ℝ)| ≤ l := by
    constructor
    · rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; simp [nrm]; positivity
    · rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; simp [nrm]; positivity
  -- the values of `det2 v` on `A`
  have himg : (S.image (det2 v)).card ≤ 3 := by
    rcases (S.image (det2 v)).eq_empty_or_nonempty with h | ⟨c₀, hc₀⟩
    · rw [h]; simp
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hc₀
    rw [Set.Finite.mem_toFinset] at hx₀
    refine le_trans (Finset.card_le_card (t := {det2 v x₀ - Λ.index, det2 v x₀, det2 v x₀ + Λ.index})
      ?_) (Finset.card_le_three)
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨k, hk⟩ := Int.dvd_sub (hdvd x hx.1) (hdvd x₀ hx₀.1)
    have hbound : |((det2 v x - det2 v x₀ : ℤ) : ℝ)| ≤ l * (U₁ + U₂) := by
      obtain ⟨d1, d2⟩ := hdiff x₀ hx₀ x hx
      have e : det2 v x - det2 v x₀ = v.1 * (x.2 - x₀.2) - v.2 * (x.1 - x₀.1) := by
        simp [det2]; ring
      rw [e]; push_cast
      push_cast at d1 d2
      calc |(v.1 : ℝ) * (x.2 - x₀.2) - v.2 * (x.1 - x₀.1)|
          ≤ |(v.1 : ℝ)| * |(x.2 : ℝ) - x₀.2| + |(v.2 : ℝ)| * |(x.1 : ℝ) - x₀.1| := by
            refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
        _ ≤ l * U₂ + l * U₁ := by
            gcongr
            · exact hcoordv.1
            · exact hcoordv.2
        _ = l * (U₁ + U₂) := by ring
    rw [hk] at hbound
    push_cast at hbound
    have hD : (0 : ℝ) < (Λ.index : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero (H := Λ))
    have hk2 : |(k : ℝ)| < 2 := by
      rw [abs_mul, abs_of_pos (by exact_mod_cast hD)] at hbound
      by_contra h; push Not at h
      have : (Λ.index : ℝ) * 2 ≤ (Λ.index : ℝ) * |(k : ℝ)| := by nlinarith
      linarith
    have hk2' : |k| < 2 := by exact_mod_cast hk2
    have : k = -1 ∨ k = 0 ∨ k = 1 := by rw [abs_lt] at hk2'; omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases this with rfl | rfl | rfl
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  -- the fibres
  have hfib : ∀ c ∈ S.image (det2 v), ((S.filter (fun x => det2 v x = c)).card : ℝ) ≤
      2 * (U₁ + U₂) / l + 1 := by
    intro c hc
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hc
    rw [Set.Finite.mem_toFinset] at hx₀
    have hn : ∀ x ∈ S.filter (fun x => det2 v x = det2 v x₀), ∃ n : ℤ, x - x₀ = n • v ∧
        |(n : ℝ)| ≤ (U₁ + U₂) / l := by
      intro x hx
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      obtain ⟨n, hn⟩ := hprim _ (Λ.sub_mem hx.1.1 hx₀.1) (by rw [det2_sub, hx.2, sub_self])
      refine ⟨n, hn, ?_⟩
      obtain ⟨d1, d2⟩ := hdiff x₀ hx₀ x hx.1
      have e1 : x.1 - x₀.1 = n * v.1 := by have := congrArg Prod.fst hn; simpa using this
      have e2 : x.2 - x₀.2 = n * v.2 := by have := congrArg Prod.snd hn; simpa using this
      rw [e1] at d1; rw [e2] at d2
      push_cast at d1 d2
      rw [le_div_iff₀ hl0]
      have hsq : ((n : ℝ) * l) ^ 2 ≤ (U₁ + U₂) ^ 2 := by
        rw [mul_pow, hl2]
        have := sq_abs ((n : ℝ) * v.1); have := sq_abs ((n : ℝ) * v.2)
        simp only [nrm]; push_cast
        nlinarith [abs_nonneg ((n : ℝ) * v.1), abs_nonneg ((n : ℝ) * v.2)]
      have := abs_le_of_sq_le_sq hsq (by positivity)
      rw [abs_mul, abs_of_pos hl0] at this
      exact this
    choose! nf hnf using hn
    have hinj : Set.InjOn nf ↑(S.filter (fun x => det2 v x = det2 v x₀)) := by
      intro x hx x' hx' h
      have h1 := (hnf x hx).1
      have h2 := (hnf x' hx').1
      rw [h] at h1
      have := h1.trans h2.symm
      exact sub_left_inj.mp this
    have := Set.ncard_le_ncard_of_injOn nf (t := Iset (-((U₁ + U₂) / l)) ((U₁ + U₂) / l))
      (fun x hx => ⟨by have := (hnf x hx).2; rw [abs_le] at this; exact this.1,
        by have := (hnf x hx).2; rw [abs_le] at this; exact this.2⟩) hinj (Iset_finite _ _)
    rw [Set.ncard_coe_finset] at this
    have h2 := Iset_card_le (α := -((U₁ + U₂) / l)) (β := (U₁ + U₂) / l)
      (by have : 0 ≤ (U₁ + U₂) / l := by positivity
          linarith)
    have : ((S.filter (fun x => det2 v x = det2 v x₀)).card : ℝ) ≤
        ((Iset (-((U₁ + U₂) / l)) ((U₁ + U₂) / l)).ncard : ℝ) := by exact_mod_cast this
    have e : 2 * (U₁ + U₂) / l = (U₁ + U₂) / l + (U₁ + U₂) / l := by ring
    linarith
  have hcard := Finset.card_le_mul_card_image S (⌊2 * (U₁ + U₂) / l + 1⌋₊) (fun c hc => by
    have := hfib c hc
    exact Nat.le_floor this)
  have hN : ((Aset Λ y₁ y₂ U₁ U₂).ncard : ℝ) = S.card := by
    rw [Set.ncard_eq_toFinset_card _ hAf]
  rw [hN]
  have h3 : (S.card : ℝ) ≤ (⌊2 * (U₁ + U₂) / l + 1⌋₊ : ℝ) * 3 := by
    have : S.card ≤ ⌊2 * (U₁ + U₂) / l + 1⌋₊ * 3 := hcard.trans (Nat.mul_le_mul_left _ himg)
    exact_mod_cast this
  have hfl : (⌊2 * (U₁ + U₂) / l + 1⌋₊ : ℝ) ≤ 2 * (U₁ + U₂) / l + 1 := Nat.floor_le (by positivity)
  nlinarith

end LatAux

namespace LatAux

lemma caseA (Λ : AddSubgroup (ℤ × ℤ)) [Λ.FiniteIndex] {v w : ℤ × ℤ} (hv : v ∈ Λ) (hw : w ∈ Λ)
    (hv0 : v ≠ 0) (hprim : Prim Λ v) (hdet : det2 v w = Λ.index) (y₁ y₂ U₁ U₂ : ℝ)
    (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) :
    ((Aset Λ y₁ y₂ U₁ U₂).ncard : ℝ) * Λ.index ≤
        (U₁ + 2 * (|(v.1 : ℝ)| + |(w.1 : ℝ)|) + 1) * (U₂ + 2 * (|(v.2 : ℝ)| + |(w.2 : ℝ)|) + 1) ∧
      max 0 (U₁ - 2 * (|(v.1 : ℝ)| + |(w.1 : ℝ)|) - 1) *
          max 0 (U₂ - 2 * (|(v.2 : ℝ)| + |(w.2 : ℝ)|) - 1) ≤
        ((Aset Λ y₁ y₂ U₁ U₂).ncard : ℝ) * Λ.index := by
  set δ₁ := |(v.1 : ℝ)| + |(w.1 : ℝ)|
  set δ₂ := |(v.2 : ℝ)| + |(w.2 : ℝ)|
  set A := Aset Λ y₁ y₂ U₁ U₂
  have hA : A ⊆ Λ := fun x hx => hx.1
  have hcount := count_eq Λ hv hw hv0 hprim hdet hA (Aset_finite Λ y₁ y₂ U₁ U₂)
  have hcount' : ((A.ncard : ℝ) * Λ.index) = ({z | xdec Λ v w z ∈ A}.ncard : ℝ) := by
    rw [hcount]; push_cast; ring
  rw [hcount']
  have hpd : ∀ z, |((z - xdec Λ v w z).1 : ℝ)| ≤ δ₁ ∧ |((z - xdec Λ v w z).2 : ℝ)| ≤ δ₂ :=
    fun z => Pset_coord Λ hv hw hv0 hprim hdet (pdec_mem Λ hv hw hv0 hprim hdet z)
  have hδ₁ : 0 ≤ δ₁ := by positivity
  have hδ₂ : 0 ≤ δ₂ := by positivity
  have hsubU : {z | xdec Λ v w z ∈ A} ⊆ Bset (y₁ - δ₁) (y₁ + U₁ + δ₁) (y₂ - δ₂) (y₂ + U₂ + δ₂) := by
    intro z hz
    obtain ⟨-, a1, a2, a3, a4⟩ := hz
    obtain ⟨b1, b2⟩ := hpd z
    rw [abs_le] at b1 b2
    simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at b1 b2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  constructor
  · have := Set.ncard_le_ncard hsubU (Bset_finite _ _ _ _)
    have h2 := Bset_card_le (α₁ := y₁ - δ₁) (β₁ := y₁ + U₁ + δ₁) (α₂ := y₂ - δ₂)
      (β₂ := y₂ + U₂ + δ₂) (by linarith) (by linarith)
    have : ({z | xdec Λ v w z ∈ A}.ncard : ℝ) ≤ (Bset (y₁ - δ₁) (y₁ + U₁ + δ₁) (y₂ - δ₂) (y₂ + U₂ + δ₂)).ncard := by
      exact_mod_cast this
    refine this.trans (h2.trans (le_of_eq ?_))
    ring
  · have hsub : Bset (y₁ + δ₁) (y₁ + U₁ - δ₁) (y₂ + δ₂) (y₂ + U₂ - δ₂) ⊆ {z | xdec Λ v w z ∈ A} := by
      intro z hz
      obtain ⟨a1, a2, a3, a4⟩ := hz
      obtain ⟨b1, b2⟩ := hpd z
      rw [abs_le] at b1 b2
      simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at b1 b2
      exact ⟨xdec_mem Λ hv hw z, by linarith, by linarith, by linarith, by linarith⟩
    have := Set.ncard_le_ncard hsub ((Bset_finite _ _ _ _).subset hsubU)
    have h2 := Bset_card_ge (y₁ + δ₁) (y₁ + U₁ - δ₁) (y₂ + δ₂) (y₂ + U₂ - δ₂)
    have : ((Bset (y₁ + δ₁) (y₁ + U₁ - δ₁) (y₂ + δ₂) (y₂ + U₂ - δ₂)).ncard : ℝ) ≤
        ({z | xdec Λ v w z ∈ A}.ncard : ℝ) := by exact_mod_cast this
    refine le_trans (le_of_eq ?_) (h2.trans this)
    congr 2 <;> ring

end LatAux

namespace LatAux

lemma max_mul_ge (U₁ U₂ a₁ a₂ : ℝ) (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    U₁ * U₂ - a₁ * U₂ - a₂ * U₁ ≤ max 0 (U₁ - a₁) * max 0 (U₂ - a₂) := by
  rcases le_total U₁ a₁ with h1 | h1 <;> rcases le_total U₂ a₂ with h2 | h2
  · rw [max_eq_left (by linarith), zero_mul]; nlinarith
  · rw [max_eq_left (by linarith), zero_mul]; nlinarith
  · rw [max_eq_left (by linarith : U₂ - a₂ ≤ 0), mul_zero]; nlinarith
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; nlinarith

lemma part1 (Λ : AddSubgroup (ℤ × ℤ)) [Λ.FiniteIndex] (y₁ y₂ U₁ U₂ : ℝ) (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) :
    |(rectCount Λ y₁ y₂ U₁ U₂ : ℝ) - U₁ * U₂ / Λ.index| ≤
      400 * (1 + max U₁ U₂ / shortestLength Λ) := by
  obtain ⟨v, hv, hv0, hmin⟩ := exists_shortest Λ
  have hprim := shortest_prim Λ hv hv0 hmin
  obtain ⟨w, hw, hdet, hred⟩ := exists_reduced Λ hv hv0 hprim
  obtain ⟨hl1, hlD, hl2D, hδ⟩ := bounds Λ hv hv0 hmin hw hdet hred
  rw [shortestLength_eq Λ hv hv0 hmin]
  set l := Real.sqrt (nrm v)
  set D : ℝ := (Λ.index : ℝ)
  set M := max U₁ U₂
  have hl0 : 0 < l := by linarith
  have hD0 : 0 < D := by linarith
  have hM1 : U₁ ≤ M := le_max_left _ _
  have hM2 : U₂ ≤ M := le_max_right _ _
  have hDl : 1 ≤ D / l := by rw [le_div_iff₀ hl0]; linarith
  have hN : (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) = ((Aset Λ y₁ y₂ U₁ U₂).ncard : ℝ) := rfl
  rw [hN]
  set N : ℝ := ((Aset Λ y₁ y₂ U₁ U₂).ncard : ℝ)
  have hN0 : 0 ≤ N := by positivity
  have hMl : 0 ≤ M / l := by positivity
  by_cases hsmall : l * (U₁ + U₂) < 2 * Λ.index
  · -- Case B
    have hB := caseB Λ hv hv0 hprim y₁ y₂ U₁ U₂ hU₁ hU₂ hsmall
    have hUD : U₁ * U₂ / D ≤ 2 * M / l := by
      rw [div_le_div_iff₀ hD0 hl0]
      have : U₁ * U₂ ≤ M * (U₁ + U₂) := by nlinarith
      have hs' : l * (U₁ + U₂) < 2 * D := hsmall
      nlinarith
    have hq : 0 ≤ U₁ * U₂ / D := by positivity
    have hBb : N ≤ 3 * (2 * (U₁ + U₂) / l + 1) := hB
    have e1 : 2 * (U₁ + U₂) / l ≤ 4 * (M / l) := by
      rw [div_le_iff₀ hl0]; rw [mul_div_assoc', div_mul_cancel₀ _ hl0.ne']; linarith
    have e2 : 2 * M / l = 2 * (M / l) := by ring
    rw [abs_le]; constructor <;> nlinarith
  · -- Case A
    push Not at hsmall
    have hMD : D / l ≤ M := by
      rw [div_le_iff₀ hl0]; have : (2 : ℝ) * Λ.index ≤ l * (U₁ + U₂) := hsmall; nlinarith
    obtain ⟨hup, hlow⟩ := caseA Λ hv hw hv0 hprim hdet y₁ y₂ U₁ U₂ hU₁ hU₂
    set a₁ := 2 * (|(v.1 : ℝ)| + |(w.1 : ℝ)|) + 1
    set a₂ := 2 * (|(v.2 : ℝ)| + |(w.2 : ℝ)|) + 1
    have ha₁ : 0 ≤ a₁ := by positivity
    have ha₂ : 0 ≤ a₂ := by positivity
    have ha₁b : a₁ ≤ 17 * (D / l) := by
      have : 8 * D / l = 8 * (D / l) := by ring
      simp only [a₁]; nlinarith [abs_nonneg (v.2 : ℝ), abs_nonneg (w.2 : ℝ)]
    have ha₂b : a₂ ≤ 17 * (D / l) := by
      have : 8 * D / l = 8 * (D / l) := by ring
      simp only [a₂]; nlinarith [abs_nonneg (v.1 : ℝ), abs_nonneg (w.1 : ℝ)]
    have hup' : N * D ≤ (U₁ + a₁) * (U₂ + a₂) := by
      have := hup; simp only [a₁, a₂, N, D] at *; convert this using 2 <;> ring
    have hlow' : max 0 (U₁ - a₁) * max 0 (U₂ - a₂) ≤ N * D := by
      have := hlow; simp only [a₁, a₂, N, D] at *; convert this using 3 <;> ring
    have hm := max_mul_ge U₁ U₂ a₁ a₂ hU₁ hU₂ ha₁ ha₂
    -- upper deviation
    have hdev1 : N - U₁ * U₂ / D ≤ 323 * (M / l) := by
      have h1 : N - U₁ * U₂ / D ≤ (a₁ * U₂ + a₂ * U₁ + a₁ * a₂) / D := by
        rw [le_div_iff₀ hD0, sub_mul, div_mul_cancel₀ _ hD0.ne']; nlinarith
      refine h1.trans ?_
      rw [div_le_iff₀ hD0]
      have hDM : D / l * D ≤ M * l * (D / l) := by
        have : D = D / l * l := by field_simp
        nlinarith
      have hsq : a₁ * a₂ ≤ 289 * (D / l) * (D / l) := by nlinarith
      have hlin : a₁ * U₂ + a₂ * U₁ ≤ 34 * (D / l) * M := by nlinarith
      have e : (D / l) * (D / l) ≤ M / l * D := by
        have : (D / l) * (D / l) = (D / l) / l * D := by field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMD hl0.le) hD0.le
      have e2 : D / l * M = M / l * D := by field_simp
      nlinarith
    have hdev2 : U₁ * U₂ / D - N ≤ 34 * (M / l) := by
      have h1 : U₁ * U₂ / D - N ≤ (a₁ * U₂ + a₂ * U₁) / D := by
        rw [le_div_iff₀ hD0, sub_mul, div_mul_cancel₀ _ hD0.ne']; linarith [hm, hlow']
      refine h1.trans ?_
      rw [div_le_iff₀ hD0]
      have e2 : D / l * M = M / l * D := by field_simp
      have m1 : a₁ * U₂ ≤ 17 * (D / l) * M := mul_le_mul ha₁b hM2 hU₂ (by positivity)
      have m2 : a₂ * U₁ ≤ 17 * (D / l) * M := mul_le_mul ha₂b hM1 hU₁ (by positivity)
      have e3 : 34 * (M / l) * D = 34 * (D / l * M) := by rw [e2]; ring
      linarith
    rw [abs_le]; constructor <;> linarith

end LatAux

namespace LatAux

/-- the rescaled norm -/
noncomputable def Fn (U₁ U₂ : ℝ) (x : ℤ × ℤ) : ℝ := max (|(x.1 : ℝ)| / U₁) (|(x.2 : ℝ)| / U₂)

lemma Fn_zsmul (U₁ U₂ : ℝ) (n : ℤ) (x : ℤ × ℤ) : Fn U₁ U₂ (n • x) = |(n : ℝ)| * Fn U₁ U₂ x := by
  simp only [Fn, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul, abs_mul, mul_div_assoc]
  rw [mul_max_of_nonneg _ _ (abs_nonneg _)]

lemma part2 (Λ : AddSubgroup (ℤ × ℤ)) [Λ.FiniteIndex] (y₁ y₂ U₁ U₂ : ℝ) (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂)
    (h : ∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
            |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) :
    (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ 400 * (U₁ * U₂ / Λ.index) := by
  obtain ⟨a, ha, b, hb, hab, a1, a2, b1, b2⟩ := h
  have hU₁p : 0 < U₁ := by
    rcases hU₁.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at a1 b1
      have : (a.1 : ℝ) = 0 := abs_nonpos_iff.mp (by linarith)
      have : (b.1 : ℝ) = 0 := abs_nonpos_iff.mp (by linarith)
      apply hab; have h1 : a.1 = 0 := by exact_mod_cast ‹(a.1 : ℝ) = 0›
      have h2 : b.1 = 0 := by exact_mod_cast this
      rw [h1, h2]; ring
  have hU₂p : 0 < U₂ := by
    rcases hU₂.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at a2 b2
      have : (a.2 : ℝ) = 0 := abs_nonpos_iff.mp (by linarith)
      have : (b.2 : ℝ) = 0 := abs_nonpos_iff.mp (by linarith)
      apply hab; have h1 : a.2 = 0 := by exact_mod_cast ‹(a.2 : ℝ) = 0›
      have h2 : b.2 = 0 := by exact_mod_cast this
      rw [h1, h2]; ring
  set F := Fn U₁ U₂
  have hFle : ∀ x : ℤ × ℤ, F x ≤ 2 → |(x.1 : ℝ)| ≤ 2 * U₁ ∧ |(x.2 : ℝ)| ≤ 2 * U₂ := by
    intro x hx
    simp only [F, Fn, max_le_iff, div_le_iff₀ hU₁p, div_le_iff₀ hU₂p] at hx
    exact ⟨by linarith, by linarith⟩
  have hFcoord : ∀ x : ℤ × ℤ, |(x.1 : ℝ)| ≤ F x * U₁ ∧ |(x.2 : ℝ)| ≤ F x * U₂ := by
    intro x
    exact ⟨(div_le_iff₀ hU₁p).mp (le_max_left _ _), (div_le_iff₀ hU₂p).mp (le_max_right _ _)⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab
  -- the candidates
  set Cs := (Bset_finite (-(2 * U₁)) (2 * U₁) (-(2 * U₂)) (2 * U₂)).toFinset.filter
    (fun x => x ∈ Λ ∧ x ≠ 0)
  have haC : a ∈ Cs := by
    simp only [Cs, Finset.mem_filter, Set.Finite.mem_toFinset]
    rw [abs_le] at a1 a2
    exact ⟨⟨a1.1, a1.2, a2.1, a2.2⟩, ha, ha0⟩
  obtain ⟨u, huC, humin⟩ := Cs.exists_min_image F ⟨a, haC⟩
  simp only [Cs, Finset.mem_filter, Set.Finite.mem_toFinset] at huC
  obtain ⟨-, hu, hu0⟩ := huC
  have hFa : F a ≤ 2 := by
    simp only [F, Fn, max_le_iff]
    exact ⟨by rw [div_le_iff₀ hU₁p]; linarith, by rw [div_le_iff₀ hU₂p]; linarith⟩
  have hFu2 : F u ≤ 2 := (humin a haC).trans hFa
  have hmin : ∀ x ∈ Λ, x ≠ 0 → F u ≤ F x := by
    intro x hx hx0
    by_contra hlt; push Not at hlt
    have hx2 := hFle x (hlt.le.trans hFu2)
    have hxC : x ∈ Cs := by
      simp only [Cs, Finset.mem_filter, Set.Finite.mem_toFinset]
      rw [abs_le, abs_le] at hx2
      exact ⟨⟨hx2.1.1, hx2.1.2, hx2.2.1, hx2.2.2⟩, hx, hx0⟩
    exact absurd (humin x hxC) (not_le.mpr hlt)
  have hFupos : 0 < F u := by
    simp only [F, Fn]
    by_contra hle; push Not at hle
    have h1 : |(u.1 : ℝ)| / U₁ ≤ 0 := (le_max_left _ _).trans hle
    have h2 : |(u.2 : ℝ)| / U₂ ≤ 0 := (le_max_right _ _).trans hle
    have e1 : (u.1 : ℝ) = 0 := abs_nonpos_iff.mp (by
      have := (div_le_iff₀ hU₁p).mp h1; linarith)
    have e2 : (u.2 : ℝ) = 0 := abs_nonpos_iff.mp (by
      have := (div_le_iff₀ hU₂p).mp h2; linarith)
    exact hu0 (Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2))
  -- `u` is primitive
  have hprim : Prim Λ u := by
    refine prim_of_noFrac Λ hu0 hu fun y hy f hf0 hf1 h1 h2 => ?_
    have r1 : (y.1 : ℝ) = (f : ℝ) * u.1 := by
      have := congrArg (fun q : ℚ => (q : ℝ)) h1; push_cast at this; exact this
    have r2 : (y.2 : ℝ) = (f : ℝ) * u.2 := by
      have := congrArg (fun q : ℚ => (q : ℝ)) h2; push_cast at this; exact this
    have hf0' : (0 : ℝ) < f := by exact_mod_cast hf0
    have hf1' : (f : ℝ) < 1 := by exact_mod_cast hf1
    have hFy : F y = (f : ℝ) * F u := by
      simp only [F, Fn, r1, r2, abs_mul, abs_of_pos hf0', mul_div_assoc]
      rw [mul_max_of_nonneg _ _ hf0'.le]
    have hy0 : y ≠ 0 := by
      intro hy0
      have h0 : F y = 0 := by rw [hy0]; simp [F, Fn]
      have := mul_pos hf0' hFupos
      linarith [hFy]
    have := hmin y hy hy0
    nlinarith
  obtain ⟨hdvd, w₀, hw₀, hdet⟩ := line_structure Λ hu0 hu hprim
  have hD0 : (0 : ℝ) < Λ.index := by
    exact_mod_cast Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero (H := Λ))
  set D : ℝ := (Λ.index : ℝ)
  -- `D ≤ 8 U₁ U₂`
  have hD8 : D ≤ 8 * U₁ * U₂ := by
    obtain ⟨α, β, rfl⟩ := repr_of_mem Λ hu hw₀ hu0 hprim hdet ha
    obtain ⟨γ, δ, rfl⟩ := repr_of_mem Λ hu hw₀ hu0 hprim hdet hb
    have e : (α • u + β • w₀).1 * (γ • u + δ • w₀).2 - (α • u + β • w₀).2 * (γ • u + δ • w₀).1 =
        (α * δ - β * γ) * Λ.index := by rw [← hdet]; simp [det2]; ring
    rw [e] at hab
    have hk : α * δ - β * γ ≠ 0 := fun h => hab (by rw [h, zero_mul])
    have hk1 : (1 : ℝ) ≤ |((α * δ - β * γ : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    have hbound : |(((α * δ - β * γ) * Λ.index : ℤ) : ℝ)| ≤ 8 * U₁ * U₂ := by
      rw [← e]; push_cast
      calc |((α • u + β • w₀).1 : ℝ) * (γ • u + δ • w₀).2 - ((α • u + β • w₀).2 : ℝ) * (γ • u + δ • w₀).1|
          ≤ |((α • u + β • w₀).1 : ℝ)| * |((γ • u + δ • w₀).2 : ℝ)| +
            |((α • u + β • w₀).2 : ℝ)| * |((γ • u + δ • w₀).1 : ℝ)| := by
            refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
        _ ≤ (2 * U₁) * (2 * U₂) + (2 * U₂) * (2 * U₁) := by gcongr
        _ = 8 * U₁ * U₂ := by ring
    push_cast at hbound hk1
    rw [abs_mul, abs_of_pos hD0] at hbound
    nlinarith
  -- `D ≤ 4 F(u) U₁ U₂`
  have hDF : D ≤ 4 * F u * U₁ * U₂ := by
    have hc : ∃ c ∈ Λ, det2 u c ≠ 0 ∧ |(c.1 : ℝ)| ≤ 2 * U₁ ∧ |(c.2 : ℝ)| ≤ 2 * U₂ := by
      by_contra hno; push Not at hno
      by_cases h1 : det2 u a = 0
      · by_cases h2 : det2 u b = 0
        · obtain ⟨n, rfl⟩ := hprim a ha h1
          obtain ⟨m, rfl⟩ := hprim b hb h2
          apply hab; simp; ring
        · exact h2 (by_contra fun hne => hno b hb hne b1 |> fun h => absurd b2 (not_le.mpr h))
      · exact h1 (by_contra fun hne => hno a ha hne a1 |> fun h => absurd a2 (not_le.mpr h))
    obtain ⟨c, hc, hcd, c1, c2⟩ := hc
    obtain ⟨k, hk⟩ := hdvd c hc
    have hk0 : k ≠ 0 := by rintro rfl; rw [hk, mul_zero] at hcd; exact hcd rfl
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have hbound : |((det2 u c : ℤ) : ℝ)| ≤ 4 * F u * U₁ * U₂ := by
      obtain ⟨u1, u2⟩ := hFcoord u
      simp only [det2]; push_cast
      calc |(u.1 : ℝ) * c.2 - u.2 * c.1| ≤ |(u.1 : ℝ)| * |(c.2 : ℝ)| + |(u.2 : ℝ)| * |(c.1 : ℝ)| := by
            refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
        _ ≤ (F u * U₁) * (2 * U₂) + (F u * U₂) * (2 * U₁) := by gcongr
        _ = 4 * F u * U₁ * U₂ := by ring
    rw [hk] at hbound; push_cast at hbound
    rw [abs_mul, abs_of_pos hD0] at hbound
    nlinarith
  -- slicing along `u`
  have hDz : (Λ.index : ℤ) ≠ 0 := by exact_mod_cast AddSubgroup.FiniteIndex.index_ne_zero (H := Λ)
  set Fu := F u
  set A := Aset Λ y₁ y₂ U₁ U₂
  have hAf := Aset_finite Λ y₁ y₂ U₁ U₂
  set S := hAf.toFinset
  have hdiff : ∀ x ∈ A, ∀ x' ∈ A, |((x'.1 - x.1 : ℤ) : ℝ)| ≤ U₁ ∧ |((x'.2 - x.2 : ℤ) : ℝ)| ≤ U₂ := by
    rintro x ⟨-, a1, a2, a3, a4⟩ x' ⟨-, b1, b2, b3, b4⟩
    push_cast
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨u1, u2⟩ := hFcoord u
  have himg : ((S.image (det2 u)).card : ℝ) ≤ 4 * Fu * U₁ * U₂ / D + 1 := by
    rcases (S.image (det2 u)).eq_empty_or_nonempty with h | ⟨c₀, hc₀⟩
    · rw [h]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hc₀
    rw [Set.Finite.mem_toFinset] at hx₀
    set X := 2 * Fu * U₁ * U₂ / D
    have hmaps : ∀ c ∈ (S.image (det2 u) : Set ℤ), (c - det2 u x₀) / (Λ.index : ℤ) ∈ Iset (-X) X := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      rw [Set.Finite.mem_toFinset] at hx
      obtain ⟨k, hk⟩ := Int.dvd_sub (hdvd x hx.1) (hdvd x₀ hx₀.1)
      rw [hk, Int.mul_ediv_cancel_left _ hDz]
      have hb : |((det2 u x - det2 u x₀ : ℤ) : ℝ)| ≤ 2 * Fu * U₁ * U₂ := by
        obtain ⟨d1, d2⟩ := hdiff x₀ hx₀ x hx
        have e : det2 u x - det2 u x₀ = u.1 * (x.2 - x₀.2) - u.2 * (x.1 - x₀.1) := by
          simp [det2]; ring
        rw [e]; push_cast; push_cast at d1 d2
        calc |(u.1 : ℝ) * (x.2 - x₀.2) - u.2 * (x.1 - x₀.1)|
            ≤ |(u.1 : ℝ)| * |(x.2 : ℝ) - x₀.2| + |(u.2 : ℝ)| * |(x.1 : ℝ) - x₀.1| := by
              refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
          _ ≤ (Fu * U₁) * U₂ + (Fu * U₂) * U₁ := by gcongr
          _ = 2 * Fu * U₁ * U₂ := by ring
      rw [hk] at hb; push_cast at hb
      rw [abs_mul, abs_of_pos hD0] at hb
      have hkX : |(k : ℝ)| ≤ X := by rw [le_div_iff₀ hD0]; linarith
      rw [abs_le] at hkX
      exact ⟨hkX.1, hkX.2⟩
    have hinj : Set.InjOn (fun c => (c - det2 u x₀) / (Λ.index : ℤ)) (S.image (det2 u) : Set ℤ) := by
      intro c hc c' hc' h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hc'
      rw [Set.Finite.mem_toFinset] at hx hx'
      obtain ⟨k, hk⟩ := Int.dvd_sub (hdvd x hx.1) (hdvd x₀ hx₀.1)
      obtain ⟨k', hk'⟩ := Int.dvd_sub (hdvd x' hx'.1) (hdvd x₀ hx₀.1)
      simp only at h
      rw [hk, hk', Int.mul_ediv_cancel_left _ hDz,
        Int.mul_ediv_cancel_left _ hDz] at h
      have : det2 u x - det2 u x₀ = det2 u x' - det2 u x₀ := by rw [hk, hk', h]
      linarith
    have := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Iset_finite _ _)
    rw [Set.ncard_coe_finset] at this
    have h2 := Iset_card_le (α := -X) (β := X) (by have : 0 ≤ X := by positivity
                                                   linarith)
    have : ((S.image (det2 u)).card : ℝ) ≤ ((Iset (-X) X).ncard : ℝ) := by exact_mod_cast this
    have e : 4 * Fu * U₁ * U₂ / D = X + X := by simp only [X]; ring
    linarith
  have hfib : ∀ c ∈ S.image (det2 u), ((S.filter (fun x => det2 u x = c)).card : ℝ) ≤ 2 / Fu + 1 := by
    intro c hc
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hc
    rw [Set.Finite.mem_toFinset] at hx₀
    have hn : ∀ x ∈ S.filter (fun x => det2 u x = det2 u x₀), ∃ n : ℤ, x - x₀ = n • u ∧
        |(n : ℝ)| ≤ 1 / Fu := by
      intro x hx
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      obtain ⟨n, hn⟩ := hprim _ (Λ.sub_mem hx.1.1 hx₀.1) (by rw [det2_sub, hx.2, sub_self])
      refine ⟨n, hn, ?_⟩
      obtain ⟨d1, d2⟩ := hdiff x₀ hx₀ x hx.1
      have hF1 : Fn U₁ U₂ (x - x₀) ≤ 1 :=
        max_le (by rw [div_le_one hU₁p]; simpa using d1) (by rw [div_le_one hU₂p]; simpa using d2)
      rw [hn, Fn_zsmul] at hF1
      rw [le_div_iff₀ hFupos]; exact hF1
    choose! nf hnf using hn
    have hinj : Set.InjOn nf ↑(S.filter (fun x => det2 u x = det2 u x₀)) := by
      intro x hx x' hx' h
      have h1 := (hnf x hx).1
      have h2 := (hnf x' hx').1
      rw [h] at h1
      exact sub_left_inj.mp (h1.trans h2.symm)
    have := Set.ncard_le_ncard_of_injOn nf (t := Iset (-(1 / Fu)) (1 / Fu))
      (fun x hx => ⟨by have := (hnf x hx).2; rw [abs_le] at this; exact this.1,
        by have := (hnf x hx).2; rw [abs_le] at this; exact this.2⟩) hinj (Iset_finite _ _)
    rw [Set.ncard_coe_finset] at this
    have h2 := Iset_card_le (α := -(1 / Fu)) (β := 1 / Fu)
      (by have : 0 ≤ 1 / Fu := by positivity
          linarith)
    have : ((S.filter (fun x => det2 u x = det2 u x₀)).card : ℝ) ≤
        ((Iset (-(1 / Fu)) (1 / Fu)).ncard : ℝ) := by exact_mod_cast this
    have e : 2 / Fu = 1 / Fu + 1 / Fu := by ring
    linarith
  have hcard := Finset.card_le_mul_card_image S (⌊2 / Fu + 1⌋₊) (fun c hc => Nat.le_floor (hfib c hc))
  have hN : ((rectCount Λ y₁ y₂ U₁ U₂ : ℕ) : ℝ) = S.card := by
    show ((A.ncard : ℕ) : ℝ) = _
    rw [Set.ncard_eq_toFinset_card _ hAf]
  rw [hN]
  have hfl : (⌊2 / Fu + 1⌋₊ : ℝ) ≤ 2 / Fu + 1 := Nat.floor_le (by positivity)
  have h3 : (S.card : ℝ) ≤ (2 / Fu + 1) * (4 * Fu * U₁ * U₂ / D + 1) := by
    have : (S.card : ℝ) ≤ (⌊2 / Fu + 1⌋₊ : ℝ) * (S.image (det2 u)).card := by exact_mod_cast hcard
    refine this.trans (mul_le_mul hfl himg (by positivity) (by positivity))
  refine h3.trans ?_
  set x := U₁ * U₂ / D
  have hx1 : 1 ≤ 8 * x := by simp only [x]; rw [mul_div_assoc', le_div_iff₀ hD0]; linarith
  have hx2 : 2 / Fu ≤ 8 * x := by
    rw [div_le_iff₀ hFupos]; simp only [x]
    rw [show 8 * (U₁ * U₂ / D) * Fu = 2 * (4 * Fu * U₁ * U₂) / D by ring, le_div_iff₀ hD0]
    linarith
  have hx3 : 4 * Fu * U₁ * U₂ / D = 4 * Fu * x := by simp only [x]; ring
  have hx0 : 0 ≤ x := by positivity
  rw [hx3]
  have e : (2 / Fu + 1) * (4 * Fu * x + 1) = 8 * x + 4 * Fu * x + 2 / Fu + 1 := by
    field_simp; ring
  rw [e]
  nlinarith

end LatAux

open LatAux in
/-- §2: planar lattice count: `U₁U₂/D₀ + O(1 + max(U₁,U₂)/l)`; and `O(U₁U₂/D₀)` when the
centered box `|x_i| ≤ 2U_i` contains two independent lattice vectors. -/
theorem lattice_count :
    ∃ C : ℝ, ∀ Λ : AddSubgroup (ℤ × ℤ), Λ.FiniteIndex → ∀ y₁ y₂ U₁ U₂ : ℝ, 0 ≤ U₁ → 0 ≤ U₂ →
      |(rectCount Λ y₁ y₂ U₁ U₂ : ℝ) - U₁ * U₂ / Λ.index| ≤
          C * (1 + max U₁ U₂ / shortestLength Λ) ∧
        ((∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
            |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) →
          (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ C * (U₁ * U₂ / Λ.index)) :=
  ⟨400, fun Λ _ y₁ y₂ U₁ U₂ hU₁ hU₂ =>
    ⟨part1 Λ y₁ y₂ U₁ U₂ hU₁ hU₂, part2 Λ y₁ y₂ U₁ U₂ hU₁ hU₂⟩⟩

/-! ## §3. The second moment -/

/-- §3: `s` is *admissible* for a set `P` of primes and a parity `e`: for some constants, at
every sufficiently large `p ∈ P` there is `j ≥ 2`, `j ≡ e (2)`, with (scale) and
`M(q) ≤ C log q`. -/
def IsAdmissible {M : ℕ} [NeZero M] (F : Newform M 2) (P : Set ℕ) (e : ℕ) (s : ℝ) : Prop :=
  1 / 3 < s ∧ s < 1 ∧ ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C ∧ ∃ P₀ : ℕ,
    ∀ p ∈ P, ∀ [Fact p.Prime], P₀ ≤ p → ∃ j : ℕ, 2 ≤ j ∧ j % 2 = e ∧
      InScale s c₁ c₂ p j ∧ secondMoment F p j ≤ C * Real.log ((p : ℝ) ^ j)

/-- §3: `A(C, χ) = ∑_{n ≥ 1} a_n χ(n) n⁻¹ e^{-2πn/C}`. -/
def Asum {M : ℕ} [NeZero M] (F : Newform M 2) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (C : ℝ) : ℂ :=
  ∑' n : ℕ, coeffF F n * χ n / n * Real.exp (-2 * Real.pi * n / C)

namespace AfeAux

variable {M : ℕ} [NeZero M] (F : Newform M 2)

/-- the twisted cusp form as a function -/
noncomputable def gT {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) : ℍ → ℂ :=
  (CuspForm.twist (L := M * q * q) (fun x : ZMod q => ψ x) (Dvd.intro q rfl)
    (Dvd.intro_left M (by ring)) F.toCuspForm : ℍ → ℂ)

lemma qexp_gT {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => coeffF F n * ψ n * (Real.exp (-(2 * Real.pi * n * t)) : ℂ))
      (gT F ψ (ofComplex (I * t))) := by
  have h := ModularForm.hasSum_qExpansion (h := 1) one_pos
    (f := CuspForm.twist (L := M * q * q) (fun x : ZMod q => ψ x) (Dvd.intro q rfl)
      (Dvd.intro_left M (by ring)) F.toCuspForm)
    (TauCeti.one_mem_strictPeriods_Gamma1_map (M * q * q)) (ofComplex (I * t))
  convert h using 1
  · funext n
    rw [CuspForm.qExpansion_twist_coeff]
    unfold coeffF
    rw [mul_comm (ψ n)]
    congr 1
    rw [Function.Periodic.qParam, ofComplex_apply_of_im_pos (by simpa using ht),
      ← Complex.exp_natCast_mul]
    push_cast
    congr 1
    rw [div_one, show (n : ℂ) * (2 * Real.pi * I * (I * t)) = n * (2 * Real.pi * t) * (I * I) by ring,
      I_mul_I]
    ring
  · rfl


lemma coeff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖coeffF F n‖ ≤ C * ((n : ℝ) + 1) := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods
    (k := 2) F.toCuspForm one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map M)
  have hC0 : 0 ≤ C := by
    have := hC 1
    simp at this
    nlinarith [norm_nonneg ((qExpansion 1 F.toCuspForm).coeff 0)]
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun n => ?_⟩
  have h1 : ‖coeffF F n‖ ^ 2 ≤ C * ((n : ℝ) + 1) ^ 2 := by
    have := hC (n + 1)
    have h2 : ‖coeffF F n‖ ^ 2 ≤ ∑ m ∈ Finset.range (n + 1), ‖(qExpansion 1 F.toCuspForm).coeff m‖ ^ 2 :=
      Finset.single_le_sum (f := fun m => ‖(qExpansion 1 F.toCuspForm).coeff m‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    push_cast at this
    linarith
  have h3 : C * ((n : ℝ) + 1) ^ 2 = (Real.sqrt C * ((n : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC0]
  rw [h3] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

lemma coeffF_zero : coeffF F 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero F.toCuspForm one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map M)

/-- the integral over `t > t₀` term by term -/
lemma tail {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    ∫ t in Set.Ioi t₀, gT F ψ (ofComplex (I * t)) =
      ∑' n : ℕ, coeffF F n * ψ n * ((Real.exp (-(2 * Real.pi * n * t₀)) / (2 * Real.pi * n) : ℝ) : ℂ) := by
  obtain ⟨Cb, hCb, hb⟩ := coeff_bound F
  set Fn : ℕ → ℝ → ℂ := fun n t => coeffF F n * ψ n * (Real.exp (-(2 * Real.pi * n * t)) : ℂ)
  have hpt : ∀ t ∈ Set.Ioi t₀, gT F ψ (ofComplex (I * t)) = ∑' n, Fn n t := fun t ht =>
    (qexp_gT F ψ t (lt_trans ht₀ ht)).tsum_eq.symm
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt]
  have hpi := Real.pi_pos
  have hint : ∀ n : ℕ, ∫ t in Set.Ioi t₀, Fn n t =
      coeffF F n * ψ n * ((Real.exp (-(2 * Real.pi * n * t₀)) / (2 * Real.pi * n) : ℝ) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Fn, coeffF_zero]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Fn]
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]
    have := integral_exp_mul_Ioi (a := -(2 * Real.pi * n)) (by nlinarith) t₀
    have e : ∀ t : ℝ, Real.exp (-(2 * Real.pi * n * t)) = Real.exp (-(2 * Real.pi * n) * t) :=
      fun t => by ring_nf
    simp_rw [e, this]
    congr 2
    field_simp
  have hintg : ∀ n : ℕ, MeasureTheory.Integrable (Fn n) (MeasureTheory.volume.restrict (Set.Ioi t₀)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Fn, coeffF_zero, zero_mul]; exact MeasureTheory.integrable_zero _ _ _
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := integrableOn_exp_mul_Ioi (a := -(2 * Real.pi * n)) (by nlinarith) t₀
    have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => ((Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ))
        (Set.Ioi t₀) := by
      have e : (fun t : ℝ => ((Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ)) =
          fun t => ((Real.exp (-(2 * Real.pi * n) * t) : ℝ) : ℂ) := by
        funext t; ring_nf
      rw [e]; exact h1.ofReal
    exact h2.const_mul _
  set r := Real.exp (-(2 * Real.pi * t₀))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsum : Summable fun n : ℕ => ∫ t in Set.Ioi t₀, ‖Fn n t‖ := by
    have hgeo : Summable fun n : ℕ => Cb * (((n : ℝ) + 1) * r ^ n) := by
      have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
      have h0 := summable_geometric_of_lt_one hr0 hr1
      refine Summable.mul_left Cb ?_
      refine (h1.add h0).congr fun n => ?_
      simp; ring
    refine Summable.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hgeo
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Fn, coeffF_zero]; positivity
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : ∀ t, ‖Fn n t‖ = ‖coeffF F n * ψ n‖ * Real.exp (-(2 * Real.pi * n) * t) := fun t => by
      simp only [Fn, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      ring_nf
    simp_rw [e]
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by nlinarith)]
    have hψ : ‖coeffF F n * ψ n‖ ≤ Cb * ((n : ℝ) + 1) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans (hb n)
    have hre : -Real.exp (-(2 * Real.pi * n) * t₀) / -(2 * Real.pi * n) ≤ r ^ n := by
      have hx : Real.exp (-(2 * Real.pi * n) * t₀) = r ^ n := by
        simp only [r]; rw [← Real.exp_natCast_mul]; ring_nf
      have h1 : 1 ≤ 2 * Real.pi * n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_gt_three]
      rw [neg_div_neg_eq, hx, div_le_iff₀ (by positivity)]
      nlinarith [pow_nonneg hr0 n]
    calc ‖coeffF F n * ψ n‖ * (-Real.exp (-(2 * Real.pi * n) * t₀) / -(2 * Real.pi * n))
        ≤ (Cb * ((n : ℝ) + 1)) * r ^ n := mul_le_mul hψ hre (by
          rw [neg_div_neg_eq]; positivity) (by positivity)
      _ = Cb * (((n : ℝ) + 1) * r ^ n) := by ring
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hintg hsum]
  exact tsum_congr hint


/-- the substitution `t = 1/(c u)` on `(0, t₀]` -/
lemma subst_inv (G : ℝ → ℂ) (c t₀ : ℝ) (hc : 0 < c) (ht₀ : 0 < t₀) :
    ∫ t in Set.Ioc 0 t₀, G t =
      ∫ u in Set.Ioi (1 / (c * t₀)), ((1 / (c * u ^ 2) : ℝ) : ℂ) * G (1 / (c * u)) := by
  set a := 1 / (c * t₀)
  have ha : 0 < a := by positivity
  set f : ℝ → ℝ := fun u => 1 / (c * u)
  have himg : f '' Set.Ioi a = Set.Ioo 0 t₀ := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, f]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu0 : 0 < u := lt_trans ha hu
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have : 1 / (c * t₀) < u := hu
      rw [div_lt_iff₀ (by positivity)] at this
      nlinarith
    · rintro ⟨h0, ht⟩
      refine ⟨1 / (c * t), ?_, by field_simp⟩
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hderiv : ∀ u ∈ Set.Ioi a, HasDerivWithinAt f (-(1 / (c * u ^ 2))) (Set.Ioi a) u := by
    intro u hu
    have hu0 : 0 < u := lt_trans ha hu
    have h1 : HasDerivAt (fun u : ℝ => c * u) c u := by
      simpa using (hasDerivAt_id u).const_mul c
    have h2 := h1.inv (by positivity)
    have e : f = fun u => (c * u)⁻¹ := by funext u; simp [f]
    rw [e]
    convert h2.hasDerivWithinAt using 1
    field_simp
  have hinj : Set.InjOn f (Set.Ioi a) := by
    intro u hu v hv h
    simp only [f] at h
    have hu0 : 0 < u := lt_trans ha hu
    have hv0 : 0 < v := lt_trans ha hv
    field_simp at h
    nlinarith
  have key := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj G
  rw [himg] at key
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, key]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : 0 < u := lt_trans ha hu
  rw [abs_neg, abs_of_pos (by positivity), Complex.real_smul]


open scoped ZMod in
lemma gT_apply {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (t : ℝ) (ht : 0 < t) :
    gT F ψ (ofComplex (I * t)) = (q : ℂ)⁻¹ * ∑ a : ZMod q, 𝓕 (fun x : ZMod q => ψ x) a *
      (F.toCuspForm : ℍ → ℂ) (ofComplex ((((a.val : ℚ) / q : ℚ) : ℂ) + (t : ℂ) * I)) := by
  unfold gT
  rw [CuspForm.twist_apply]
  congr 2; ext a; congr 2
  ext
  rw [ofComplex_apply_of_im_pos (by simpa using ht), ofComplex_apply_of_im_pos (by simpa using ht)]
  simp only [coe_vadd]
  push_cast
  ring_nf

open scoped ZMod in
lemma integrableOn_gT (E : WeierstrassCurve ℚ) [E.IsElliptic] {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) :
    MeasureTheory.IntegrableOn (fun t : ℝ => gT F ψ (ofComplex (I * t))) (Set.Ioi 0) := by
  have h : MeasureTheory.IntegrableOn (fun t : ℝ => (q : ℂ)⁻¹ * ∑ a : ZMod q,
      𝓕 (fun x : ZMod q => ψ x) a *
        (F.toCuspForm : ℍ → ℂ) (ofComplex ((((a.val : ℚ) / q : ℚ) : ℂ) + (t : ℂ) * I))) (Set.Ioi 0) := by
    refine MeasureTheory.Integrable.const_mul ?_ _
    refine MeasureTheory.integrable_finsetSum _ fun a _ => ?_
    exact (integrableOn_modSym E F _).const_mul _
  exact h.congr_fun (fun t ht => (gT_apply F ψ t ht).symm) measurableSet_Ioi

lemma twistedL_eq_int {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    twistedL F ψ = 2 * Real.pi * ∫ t : ℝ in Set.Ioi 0, gT F ψ (ofComplex (I * t)) := by
  unfold twistedL
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero, CuspForm.Λ_eq_mellin, Gammaℂ_one, mellin]
  have e : ∀ t : ℝ, (t : ℂ) ^ ((1 : ℂ) - 1) •
      (CuspForm.twist (L := M * q * q) (fun x : ZMod q => ψ x) (Dvd.intro q rfl)
        (Dvd.intro_left M (by ring)) F.toCuspForm) (ofComplex (I * t)) = gT F ψ (ofComplex (I * t)) :=
    fun t => by simp [gT]
  simp_rw [e]
  rw [one_div, div_inv_eq_mul]
  ring


lemma asum_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 < C) :
    Asum F ψ C = 2 * Real.pi * ∑' n : ℕ, coeffF F n * ψ n *
      ((Real.exp (-(2 * Real.pi * n * (1 / C))) / (2 * Real.pi * n) : ℝ) : ℂ) := by
  unfold Asum
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have e : -(2 * Real.pi * n * (1 / C)) = -2 * Real.pi * n / C := by field_simp
  rw [e]
  push_cast
  field_simp

end AfeAux

open AfeAux in
/-- **The functional equation of the primitive twist** (cited input, not a challenge target), in
the form of the Fricke involution on the twisted form `f ⊗ χ` (with `q`-expansion
`∑ aₙ χ(n) qⁿ`, `AfeAux.gT`): for `χ` primitive modulo `q` coprime to the level `N`,
`(f ⊗ χ)(i/(N q² u)) = w χ(N) τ(χ)²/q · N q² u² · (f ⊗ χ̄)(i u)` for `u > 0`, with
`w = ±1` the root number of `E` (Iwaniec–Kowalski, Prop. 14.20). -/
theorem twist_fricke (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) :
    ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ q : ℕ, ∀ [NeZero q], Nat.Coprime q M →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ u : ℝ, 0 < u →
        gT F χ (ofComplex (I * ((1 / ((M : ℝ) * q ^ 2 * u) : ℝ) : ℂ))) =
          w * χ (M : ZMod q) * tau χ ^ 2 / q * (((M : ℝ) * q ^ 2 * u ^ 2 : ℝ) : ℂ) *
            gT F χ⁻¹ (ofComplex (I * (u : ℂ))) := by
  sorry

open AfeAux in
/-- §3, (afe): for primitive `χ` modulo `q` coprime to the level `N`, and `C > 0`,
`L(E,χ,1) = A(C,χ) + w_E χ(N) τ(χ)²/q · A(Nq²/C, χ̄)`, with a sign `w_E = ±1` independent of
`χ` and `C` (the root number of `E`). -/
theorem afe (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (hF : E.IsNewformOf F) :
    ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ q : ℕ, ∀ [NeZero q], Nat.Coprime q M →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ C : ℝ, 0 < C →
        twistedL F χ = Asum F χ C +
          w * χ (M : ZMod q) * tau χ ^ 2 / q * Asum F χ⁻¹ (M * q ^ 2 / C) := by
  obtain ⟨w, hw, hfr⟩ := twist_fricke E F hF
  refine ⟨w, hw, fun q _ hq χ hχ C hC => ?_⟩
  set c : ℝ := (M : ℝ) * q ^ 2
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : 0 < c := by positivity
  set t₀ := 1 / C
  have ht₀ : 0 < t₀ := by positivity
  set κ := w * χ (M : ZMod q) * tau χ ^ 2 / q
  have hint := integrableOn_gT F E χ
  have hsplit : ∫ t : ℝ in Set.Ioi 0, gT F χ (ofComplex (I * t)) =
      (∫ t in Set.Ioc 0 t₀, gT F χ (ofComplex (I * t))) +
        ∫ t in Set.Ioi t₀, gT F χ (ofComplex (I * t)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀.le]
    exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi ht₀.le))
  have hlow : ∫ t in Set.Ioc 0 t₀, gT F χ (ofComplex (I * t)) =
      κ * ∫ u in Set.Ioi (1 / (c * t₀)), gT F χ⁻¹ (ofComplex (I * u)) := by
    rw [subst_inv (fun t : ℝ => gT F χ (ofComplex (I * t))) c t₀ hc ht₀, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := lt_trans (div_pos one_pos (mul_pos hc ht₀)) hu
    have := hfr q hq χ hχ u hu0
    rw [this]
    simp only [κ, c]
    have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
    have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    have hu0' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    push_cast
    field_simp
  have hX : 1 / (c * t₀) = 1 / ((M : ℝ) * q ^ 2 / C) := by simp only [c, t₀]; field_simp
  have hX0 : (0 : ℝ) < (M : ℝ) * q ^ 2 / C := by positivity
  rw [twistedL_eq_int, hsplit, hlow, AfeAux.tail F χ t₀ ht₀, hX,
    AfeAux.tail F χ⁻¹ (1 / ((M : ℝ) * q ^ 2 / C)) (by positivity),
    asum_eq F χ C hC, asum_eq F χ⁻¹ ((M : ℝ) * q ^ 2 / C) hX0]
  simp only [t₀, κ]
  ring

/-! ## §4. A lower bound for a fourth moment -/

/-- §4: the cutoff `w`: smooth, valued in `[0,1]`, `= 1` on `[0,1/2]`, `= 0` on `[1,∞)`. -/
def IsCutoff (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) w ∧ (∀ x, 0 ≤ x → 0 ≤ w x ∧ w x ≤ 1) ∧
    (∀ x, 0 ≤ x → x ≤ 1 / 2 → w x = 1) ∧ ∀ x, 1 ≤ x → w x = 0

/-- §4: `Z = exp(p^β)`. -/
def Zpar (p : ℕ) (β : ℝ) : ℝ := Real.exp ((p : ℝ) ^ β)

/-- §4: `Y = exp(p^{β/2})`. -/
def Ypar (p : ℕ) (β : ℝ) : ℝ := Real.exp ((p : ℝ) ^ (β / 2))

/-- §4: the indices `1 ≤ n ≤ U` with `p ∤ n` (the support of `w(n/U)` within `n ≥ 1`). -/
def idx (p : ℕ) (U : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊U⌋₊).filter (fun n => ¬ p ∣ n)

/-- §4: `P_U(χ) = ∑_{p ∤ n} λ_f(n) n^{-1/2} w(n/U) χ(n)`. -/
def PU {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (p : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (U : ℝ) : ℂ :=
  ∑ n ∈ idx p U, lam F n / Real.sqrt n * w (n / U) * χ n

/-- §4: `T_U(a) = ∑_{η ∈ Δ} ∑_{p ∤ n} λ_f(n) n^{-1/2} w(n/U) e_q(aηn)`. -/
def TU {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (p j : ℕ) [Fact p.Prime] (U : ℝ)
    (a : ZMod (p ^ j)) : ℂ :=
  ∑ η ∈ (Delta p j : Set (ZMod (p ^ j))ˣ).toFinset, ∑ n ∈ idx p U,
    lam F n / Real.sqrt n * w (n / U) * ZMod.stdAddChar (a * (η : ZMod (p ^ j)) * (n : ZMod (p ^ j)))

/-- §4: `J = q⁻¹ ∑_{a mod q} |T_Z(a) - T_Y(a)|⁴` (all residues). -/
def fourthMoment {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (p j : ℕ) [Fact p.Prime]
    (β : ℝ) : ℝ :=
  (∑ a : ZMod (p ^ j), ‖TU F w p j (Zpar p β) a - TU F w p j (Ypar p β) a‖ ^ 4) / (p ^ j : ℝ)

/-! ## (mix): the upper bound -/

section MixSec
open scoped ComplexConjugate


namespace MixU

variable (p : ℕ) [hpf : Fact p.Prime] (j : ℕ)

/-- the unit attached to an index prime to `p` -/
noncomputable def uN (n : ℕ) : (ZMod (p ^ j))ˣ :=
  if h : Nat.Coprime n (p ^ j) then ZMod.unitOfCoprime n h else 1

lemma uN_val (n : ℕ) (hn : ¬ p ∣ n) : ((uN p j n : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) = n := by
  have h : Nat.Coprime n (p ^ j) :=
    (((Nat.Prime.coprime_iff_not_dvd hpf.out).mpr hn).symm).pow_right j
  rw [uN, dif_pos h]; rfl

lemma char_uN (χ : DirichletCharacter ℂ (p ^ j)) (n : ℕ) (hn : ¬ p ∣ n) :
    χ (n : ZMod (p ^ j)) = χ (uN p j n : ZMod (p ^ j)) := by rw [uN_val p j n hn]

/-- expansion of the mean square over `𝒳` -/
lemma ms_expand (hp : p ≠ 2) (hj : 2 ≤ j) (S : Finset ℕ) (hS : ∀ n ∈ S, ¬ p ∣ n) (x : ℕ → ℂ) :
    ∑ χ ∈ Xchars p j, ‖∑ n ∈ S, x n * χ (n : ZMod (p ^ j))‖ ^ 2 ≤
      ∑ n ∈ S, ∑ m ∈ S, ‖x n‖ * ‖x m‖ *
        ((if uN p j n * (uN p j m)⁻¹ ∈ Delta p j then (p : ℝ) ^ (j - 1) else 0) +
          (if uN p j n * (uN p j m)⁻¹ ∈ FourierAux.Hj p j then (p : ℝ) ^ (j - 2) else 0)) := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * conj z).re := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hconj : ∀ (χ : DirichletCharacter ℂ (p ^ j)) (m : ℕ), ¬ p ∣ m →
      conj (χ (m : ZMod (p ^ j))) = χ ((uN p j m)⁻¹ : (ZMod (p ^ j))ˣ) := by
    intro χ m hm
    rw [char_uN p j χ m hm]
    have h1 : χ (uN p j m : ZMod (p ^ j)) * χ ((uN p j m)⁻¹ : (ZMod (p ^ j))ˣ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h2 : ‖χ (uN p j m : ZMod (p ^ j))‖ = 1 := χ.unit_norm_eq_one _
    have h3 : χ (uN p j m : ZMod (p ^ j)) * conj (χ (uN p j m : ZMod (p ^ j))) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; simp
    have hne : χ (uN p j m : ZMod (p ^ j)) ≠ 0 := by
      intro h; rw [h] at h2; simp at h2
    exact mul_left_cancel₀ hne (h3.trans h1.symm)
  have hexp : ∀ χ : DirichletCharacter ℂ (p ^ j), ‖∑ n ∈ S, x n * χ (n : ZMod (p ^ j))‖ ^ 2 =
      (∑ n ∈ S, ∑ m ∈ S, x n * conj (x m) *
        χ ((uN p j n * (uN p j m)⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j))).re := by
    intro χ
    rw [hsq, map_sum, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul, hconj χ m (hS m hm), char_uN p j χ n (hS n hn), Units.val_mul, map_mul]
    ring
  simp_rw [hexp]
  rw [← Complex.re_sum, Finset.sum_comm]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [← Finset.mul_sum, norm_mul, norm_mul, Complex.norm_conj,
    FourierAux.sum_Xchars hp j hj]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sub_le _ _).trans ?_
  gcongr <;> split_ifs <;> simp

end MixU

namespace MixU

lemma tame_of (p i : ℕ) (a b : ℕ) (hb : 1 ≤ b) (hab : Nat.Coprime a b) (hpa : ¬ p ∣ a)
    (hpb : ¬ p ∣ b) (η : (ZMod (p ^ i))ˣ) (hη : η ∈ Delta p i)
    (h : (a : ZMod (p ^ i)) = η * (b : ZMod (p ^ i))) : IsTame p i ((a : ℚ) / b) := by
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  have hc : Nat.Coprime (a : ℤ).natAbs (b : ℤ).natAbs := by simpa using hab
  have hnum : ((a : ℚ) / b).num = a := by
    have := Rat.num_div_eq_of_coprime hb0 hc; push_cast at this; exact this
  have hden : (((a : ℚ) / b).den : ℤ) = b := by
    have := Rat.den_div_eq_of_coprime hb0 hc; push_cast at this; exact this
  have hden' : ((a : ℚ) / b).den = b := by exact_mod_cast hden
  refine ⟨?_, ?_, η, hη, ?_⟩
  · rw [hnum]; exact_mod_cast hpa
  · rw [hden']; exact hpb
  · rw [hnum, hden']; push_cast; exact h

end MixU

namespace MixU

variable {M : ℕ} [NeZero M] (F : Newform M 2)

/-- the sum over pairs in a common class, grouped by the reduced ratio -/
lemma pair_bound (p i : ℕ) [hpf : Fact p.Prime] (S : Finset ℕ) (V₁ V₂ : ℝ) (h1 : 1 ≤ V₁)
    (h12 : V₁ ≤ V₂) (hS : ∀ n ∈ S, V₁ ≤ n ∧ (n : ℝ) ≤ V₂ ∧ ¬ p ∣ n)
    (hQ : V₂ ^ 8 ≤ (p : ℝ) ^ i) (Cl : ℝ)
    (hline : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)))
    (Ct : ℝ)
    (htail : (∑ ab ∈ (Finset.Icc 1 (p ^ i) ×ˢ Finset.Icc 1 (p ^ i)).filter (fun ab =>
            Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧ (1 : ℝ) < (ab.1 * ab.2 : ℝ) ∧
              (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)),
          ((ab.1.divisors.card : ℝ) ^ 2 * (ab.2.divisors.card : ℝ) ^ 2 *
            (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2))) ≤ Ct) :
    ∑ n ∈ S, ∑ m ∈ S, ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) *
      (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0) ≤
      Cl * (1 + Real.log (V₂ / V₁)) * (1 + Ct) := by
  classical
  have hpp := hpf.out
  have hV₂ : 1 ≤ V₂ := h1.trans h12
  -- `Cl ≥ 0`
  have hCl : 0 ≤ Cl := by
    have h := hline 1 1 le_rfl le_rfl 1 1 le_rfl le_rfl
    have h0 : 0 ≤ ∑ l ∈ (Finset.Icc 1 ⌊(1 : ℝ)⌋₊).filter (fun l : ℕ => (1 : ℝ) ≤ (l : ℝ)),
        ‖lam F (1 * l) * lam F (1 * l)‖ / l := Finset.sum_nonneg fun _ _ => by positivity
    have e : Cl * ((Nat.divisors 1).card : ℝ) ^ 2 * ((Nat.divisors 1).card : ℝ) ^ 2 *
        (1 + Real.log (1 / 1)) = Cl := by simp
    linarith
  set f : ℕ → ℕ → ℝ := fun n m => ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m)
  have hf0 : ∀ n m, 0 ≤ f n m := fun n m => by positivity
  set cond : ℕ × ℕ → Prop := fun nm =>
    ∃ η ∈ Delta p i, (nm.1 : ZMod (p ^ i)) = η * (nm.2 : ZMod (p ^ i))
  set R := (S ×ˢ S).filter cond
  have hL : ∑ n ∈ S, ∑ m ∈ S, f n m *
      (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0) =
      ∑ nm ∈ R, f nm.1 nm.2 := by
    rw [Finset.sum_filter, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun nm _ => ?_
    split_ifs <;> simp
  rw [hL]
  set φ : ℕ × ℕ → ℕ × ℕ := fun nm => (nm.1 / Nat.gcd nm.1 nm.2, nm.2 / Nat.gcd nm.1 nm.2)
  set T := ((Finset.Icc 1 (p ^ i)) ×ˢ (Finset.Icc 1 (p ^ i))).filter (fun ab =>
    Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧
      (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ))
  have hV2Q : V₂ ^ 2 ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ) := by
    have : (V₂ ^ 8) ^ (1 / 4 : ℝ) = V₂ ^ 2 := by
      rw [show (V₂ ^ 8 : ℝ) = V₂ ^ (8 : ℝ) by norm_cast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← this]
    exact Real.rpow_le_rpow (by positivity) hQ (by norm_num)
  have hVQ : V₂ ≤ (p : ℝ) ^ i := by
    calc V₂ ≤ V₂ ^ 8 := by
          calc V₂ = V₂ ^ 1 := (pow_one _).symm
            _ ≤ V₂ ^ 8 := pow_le_pow_right₀ hV₂ (by norm_num)
      _ ≤ _ := hQ
  -- the facts about a pair in `R`
  have hR : ∀ nm ∈ R, 1 ≤ nm.1 ∧ 1 ≤ nm.2 ∧ (V₁ ≤ nm.1 ∧ (nm.1 : ℝ) ≤ V₂) ∧
      (V₁ ≤ nm.2 ∧ (nm.2 : ℝ) ≤ V₂) ∧ ¬ p ∣ nm.1 ∧ ¬ p ∣ nm.2 ∧ cond nm := by
    intro nm hnm
    obtain ⟨hnm, hc⟩ := Finset.mem_filter.mp hnm
    obtain ⟨hn, hm⟩ := Finset.mem_product.mp hnm
    obtain ⟨a1, a2, a3⟩ := hS _ hn
    obtain ⟨b1, b2, b3⟩ := hS _ hm
    have : (1 : ℝ) ≤ nm.1 := h1.trans a1
    have : (1 : ℝ) ≤ nm.2 := h1.trans b1
    exact ⟨by exact_mod_cast ‹(1 : ℝ) ≤ nm.1›, by exact_mod_cast ‹(1 : ℝ) ≤ nm.2›,
      ⟨a1, a2⟩, ⟨b1, b2⟩, a3, b3, hc⟩
  have hmaps : ∀ nm ∈ R, φ nm ∈ T := by
    intro nm hnm
    obtain ⟨hn1, hm1, ⟨-, hn2⟩, ⟨-, hm2⟩, hpn, hpm, η, hη, hcong⟩ := hR nm hnm
    show (nm.1 / Nat.gcd nm.1 nm.2, nm.2 / Nat.gcd nm.1 nm.2) ∈ T
    set g := Nat.gcd nm.1 nm.2
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn1
    have hna : nm.1 = g * (nm.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hmb : nm.2 = g * (nm.2 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have ha1 : 1 ≤ nm.1 / g := Nat.div_pos (Nat.gcd_le_left _ hn1) hg
    have hb1 : 1 ≤ nm.2 / g := Nat.div_pos (Nat.gcd_le_right _ hm1) hg
    have hcop : Nat.Coprime (nm.1 / g) (nm.2 / g) := Nat.coprime_div_gcd_div_gcd hg
    have hpg : ¬ p ∣ g := fun h => hpn (h.trans (Nat.gcd_dvd_left _ _))
    have hpa : ¬ p ∣ nm.1 / g := fun h => hpn (hna ▸ dvd_mul_of_dvd_right h g)
    have hpb : ¬ p ∣ nm.2 / g := fun h => hpm (hmb ▸ dvd_mul_of_dvd_right h g)
    have hgu : IsUnit (g : ZMod (p ^ i)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact (((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpg).symm).pow_right i
    have htame : IsTame p i (((nm.1 / g : ℕ) : ℚ) / (nm.2 / g : ℕ)) := by
      refine tame_of p i _ _ hb1 hcop hpa hpb η hη ?_
      have h' : (g : ZMod (p ^ i)) * ((nm.1 / g : ℕ) : ZMod (p ^ i)) =
          (g : ZMod (p ^ i)) * ((η : ZMod (p ^ i)) * ((nm.2 / g : ℕ) : ZMod (p ^ i))) := by
        have e1 : ((nm.1 : ℕ) : ZMod (p ^ i)) = (g : ZMod (p ^ i)) * ((nm.1 / g : ℕ) : ZMod (p ^ i)) := by
          conv_lhs => rw [hna]
          push_cast; ring
        have e2 : ((nm.2 : ℕ) : ZMod (p ^ i)) = (g : ZMod (p ^ i)) * ((nm.2 / g : ℕ) : ZMod (p ^ i)) := by
          conv_lhs => rw [hmb]
          push_cast; ring
        rw [← e1, hcong, e2]; ring
      exact hgu.mul_left_cancel h'
    have hle1 : nm.1 / g ≤ nm.1 := Nat.div_le_self _ _
    have hle2 : nm.2 / g ≤ nm.2 := Nat.div_le_self _ _
    have hn' : (nm.1 : ℝ) ≤ (p : ℝ) ^ i := hn2.trans hVQ
    have hm' : (nm.2 : ℝ) ≤ (p : ℝ) ^ i := hm2.trans hVQ
    have hnQ : nm.1 ≤ p ^ i := by exact_mod_cast hn'
    have hmQ : nm.2 ≤ p ^ i := by exact_mod_cast hm'
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩,
      Finset.mem_Icc.mpr ⟨hb1, by omega⟩⟩, hcop, htame, ?_⟩
    have h1' : ((nm.1 / g : ℕ) : ℝ) ≤ V₂ := (Nat.cast_le.mpr hle1).trans hn2
    have h2' : ((nm.2 / g : ℕ) : ℝ) ≤ V₂ := (Nat.cast_le.mpr hle2).trans hm2
    calc ((nm.1 / g : ℕ) : ℝ) * ((nm.2 / g : ℕ) : ℝ) ≤ V₂ * V₂ :=
          mul_le_mul h1' h2' (Nat.cast_nonneg _) (by linarith)
      _ = V₂ ^ 2 := by ring
      _ ≤ _ := hV2Q
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set D : ℕ → ℝ := fun a => (a.divisors.card : ℝ) ^ 2
  have hlogV : 0 ≤ Real.log (V₂ / V₁) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hfib : ∀ ab ∈ T, ∑ nm ∈ R.filter (fun nm => φ nm = ab), f nm.1 nm.2 ≤
      Cl * D ab.1 * D ab.2 * (1 + Real.log (V₂ / V₁)) / Real.sqrt (ab.1 * ab.2) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨hab1, -, -⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    set H : ℝ := max 1 (V₁ / min (a : ℝ) b)
    set H' : ℝ := V₂ / max (a : ℝ) b
    set G := (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ))
    have hmin : 0 < min (a : ℝ) b := lt_min (by linarith) (by linarith)
    have hmax : 0 < max (a : ℝ) b := lt_max_of_lt_left (by linarith)
    have hsub : R.filter (fun nm => φ nm = (a, b)) ⊆ G.image (fun g => (g * a, g * b)) := by
      intro nm hnm
      obtain ⟨hnmR, hφ⟩ := Finset.mem_filter.mp hnm
      obtain ⟨hn1, hm1, ⟨hn0, hn2⟩, ⟨hm0, hm2⟩, -, -, -⟩ := hR nm hnmR
      have hφ1 : nm.1 / Nat.gcd nm.1 nm.2 = a := congrArg Prod.fst hφ
      have hφ2 : nm.2 / Nat.gcd nm.1 nm.2 = b := congrArg Prod.snd hφ
      set g := Nat.gcd nm.1 nm.2
      have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn1
      have hna : nm.1 = g * a := by rw [← hφ1, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      have hmb : nm.2 = g * b := by rw [← hφ2, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      refine Finset.mem_image.mpr ⟨g, ?_, ?_⟩
      · have hga : (g : ℝ) * a ≤ V₂ := by
          have : ((g * a : ℕ) : ℝ) ≤ V₂ := hna ▸ hn2
          push_cast at this; exact this
        have hgb : (g : ℝ) * b ≤ V₂ := by
          have : ((g * b : ℕ) : ℝ) ≤ V₂ := hmb ▸ hm2
          push_cast at this; exact this
        have hga' : V₁ ≤ (g : ℝ) * a := by
          have : V₁ ≤ ((g * a : ℕ) : ℝ) := hna ▸ hn0
          push_cast at this; exact this
        have hgb' : V₁ ≤ (g : ℝ) * b := by
          have : V₁ ≤ ((g * b : ℕ) : ℝ) := hmb ▸ hm0
          push_cast at this; exact this
        have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg, Nat.le_floor ?_⟩, ?_⟩
        · rw [le_div_iff₀ hmax]
          rcases max_choice (a : ℝ) b with h | h <;> rw [h] <;> linarith
        · refine max_le (by exact_mod_cast hg) ?_
          rw [div_le_iff₀ hmin]
          rcases min_choice (a : ℝ) b with h | h <;> rw [h] <;> linarith
      · exact Prod.ext hna.symm hmb.symm
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf0 _ _).trans ?_
    rw [Finset.sum_image (fun g _ g' _ h => by
      have := congrArg Prod.fst h
      exact Nat.eq_of_mul_eq_mul_right ha1 this)]
    have hterm : ∀ g ∈ G, f (g * a) (g * b) =
        ‖lam F (a * g) * lam F (b * g)‖ / g / Real.sqrt (a * b) := by
      intro g hg
      have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
      have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
      simp only [f]
      have hs : Real.sqrt ((g * a : ℕ) : ℝ) * Real.sqrt ((g * b : ℕ) : ℝ) =
          g * Real.sqrt (a * b) := by
        push_cast
        rw [← Real.sqrt_mul (by positivity), show (g : ℝ) * a * (g * b) = g ^ 2 * (a * b) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hg0.le]
      rw [norm_mul, mul_comm a g, mul_comm b g]
      rw [div_mul_div_comm, hs]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hsq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff_of_pos_right hsq]
    by_cases hHH : H ≤ H'
    · have hl := hline a b ha1 hb1 H H' (le_max_left _ _) hHH
      refine hl.trans ?_
      have hH0 : 0 < H := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hrat : H' / H ≤ V₂ / V₁ := by
        have hHge : V₁ / max (a : ℝ) b ≤ H :=
          le_trans (div_le_div_of_nonneg_left (by linarith) hmin (min_le_max)) (le_max_right _ _)
        rw [div_le_div_iff₀ hH0 (by linarith)]
        have : V₁ ≤ H * max (a : ℝ) b := by rwa [div_le_iff₀ hmax] at hHge
        simp only [H']
        rw [div_mul_eq_mul_div, div_le_iff₀ hmax]
        nlinarith
      have hlog : Real.log (H' / H) ≤ Real.log (V₂ / V₁) :=
        Real.log_le_log (div_pos (by linarith) hH0) hrat
      have hD : 0 ≤ Cl * D a * D b := by simp only [D]; positivity
      simp only [D] at hD ⊢
      exact mul_le_mul_of_nonneg_left (by linarith) hD
    · have hG : G = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
        obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
        have h3 : (l : ℝ) ≤ H' := by
          have := (Finset.mem_Icc.mp hl1).2
          have h4 : (l : ℝ) ≤ ⌊H'⌋₊ := by exact_mod_cast this
          exact h4.trans (Nat.floor_le (by positivity))
        exact hHH (hl2.trans h3)
      rw [hG, Finset.sum_empty]
      simp only [D]; positivity
  refine (Finset.sum_le_sum hfib).trans ?_
  have e : ∀ ab ∈ T, Cl * D ab.1 * D ab.2 * (1 + Real.log (V₂ / V₁)) / Real.sqrt (ab.1 * ab.2) =
      Cl * (1 + Real.log (V₂ / V₁)) * (D ab.1 * D ab.2 / Real.sqrt (ab.1 * ab.2)) := by
    intro ab _; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun ab => (1 : ℝ) < (ab.1 * ab.2 : ℝ)), add_comm]
  refine add_le_add ?_ ?_
  · calc ∑ ab ∈ T.filter (fun ab => ¬ (1 : ℝ) < (ab.1 * ab.2 : ℝ)),
          D ab.1 * D ab.2 / Real.sqrt (ab.1 * ab.2)
        ≤ ∑ ab ∈ ({(1, 1)} : Finset (ℕ × ℕ)), D ab.1 * D ab.2 / Real.sqrt (ab.1 * ab.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by simp only [D]; positivity
          intro ab hab
          obtain ⟨hT, hlt⟩ := Finset.mem_filter.mp hab
          obtain ⟨hab1, -, -⟩ := Finset.mem_filter.mp hT
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab1
          have ha1 : 1 ≤ ab.1 := (Finset.mem_Icc.mp ha).1
          have hb1 : 1 ≤ ab.2 := (Finset.mem_Icc.mp hb).1
          push_neg at hlt
          have : ab.1 * ab.2 ≤ 1 := by exact_mod_cast hlt
          have h1 : ab.1 = 1 := by nlinarith
          have h2 : ab.2 = 1 := by nlinarith
          simp [Prod.ext_iff, h1, h2]
      _ = 1 := by simp [D]
  · refine le_trans ?_ htail
    refine le_trans (Finset.sum_le_sum fun ab hab => (show D ab.1 * D ab.2 / Real.sqrt (ab.1 * ab.2) ≤
        D ab.1 * D ab.2 * (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2) from ?_)) ?_
    · have h1 := (Finset.mem_filter.mp hab).2
      have hl : 0 ≤ Real.log ((ab.1 : ℝ) * ab.2) := Real.log_nonneg h1.le
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact le_mul_of_one_le_right (by simp only [D]; positivity) (by linarith)
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ab hab _ => ?_
      · intro ab hab
        obtain ⟨hT, hlt⟩ := Finset.mem_filter.mp hab
        obtain ⟨hab1, hcop, htame, hQ4⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_filter.mpr ⟨hab1, hcop, htame, hlt, hQ4⟩
      · have h1 := (Finset.mem_filter.mp hab).2.2.2.1
        have hl : 0 ≤ Real.log ((ab.1 : ℝ) * ab.2) := Real.log_nonneg h1.le
        have : 0 ≤ 1 + Real.log ((ab.1 : ℝ) * ab.2) := by linarith
        positivity

end MixU

namespace MixU

lemma cond_Delta (p j : ℕ) [hpf : Fact p.Prime] (n m : ℕ) (hn : ¬ p ∣ n) (hm : ¬ p ∣ m)
    (h : uN p j n * (uN p j m)⁻¹ ∈ Delta p j) :
    ∃ η ∈ Delta p j, (n : ZMod (p ^ j)) = η * (m : ZMod (p ^ j)) := by
  refine ⟨_, h, ?_⟩
  rw [Units.val_mul, uN_val p j n hn, mul_assoc]
  have : ((uN p j m)⁻¹ : (ZMod (p ^ j))ˣ).val * (m : ZMod (p ^ j)) = 1 := by
    rw [← uN_val p j m hm]; exact Units.inv_mul _
  rw [this, mul_one]

lemma cond_Hj (p j : ℕ) [hpf : Fact p.Prime] (n m : ℕ) (hn : ¬ p ∣ n) (hm : ¬ p ∣ m)
    (h : uN p j n * (uN p j m)⁻¹ ∈ FourierAux.Hj p j) :
    ∃ η ∈ Delta p (j - 1), (n : ZMod (p ^ (j - 1))) = η * (m : ZMod (p ^ (j - 1))) := by
  refine ⟨_, h, ?_⟩
  have hd : p ^ (j - 1) ∣ p ^ j := pow_dvd_pow p (Nat.sub_le j 1)
  have hc : ∀ k : ℕ, ((k : ZMod (p ^ j)).cast : ZMod (p ^ (j - 1))) = (k : ZMod (p ^ (j - 1))) :=
    fun k => ZMod.cast_natCast hd k
  have hr : ∀ u : (ZMod (p ^ j))ˣ, ((redUnits p j u : (ZMod (p ^ (j - 1)))ˣ) : ZMod (p ^ (j - 1))) =
      ((u : ZMod (p ^ j)).cast : ZMod (p ^ (j - 1))) := fun u => rfl
  rw [map_mul, Units.val_mul, hr, uN_val p j n hn, hc, mul_assoc]
  have : ((redUnits p j (uN p j m)⁻¹ : (ZMod (p ^ (j - 1)))ˣ) : ZMod (p ^ (j - 1))) *
      (m : ZMod (p ^ (j - 1))) = 1 := by
    rw [← hc m, ← uN_val p j m hm, ← hr, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one]
  rw [this, mul_one]

end MixU

namespace MixU

/-- **the upper bound in (mix)**, for arbitrary weights of modulus at most one -/
lemma upper (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (hF : E.IsNewformOf F) (s c₁ c₂ : ℝ) (hs : 1 / 3 < s ∧ s < 1) (hc : 0 < c₁ ∧ c₁ ≤ c₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → ∀ V₁ V₂ : ℝ, 1 ≤ V₁ → V₁ ≤ V₂ → V₂ ^ 8 ≤ (p : ℝ) ^ (j - 1) →
      ∀ S : Finset ℕ, (∀ n ∈ S, V₁ ≤ n ∧ (n : ℝ) ≤ V₂ ∧ ¬ p ∣ n) → ∀ ω : ℕ → ℂ,
        (∀ n, ‖ω n‖ ≤ 1) →
        (∑ χ ∈ Xchars p j, ‖∑ n ∈ S, lam F n / Real.sqrt n * ω n * χ (n : ZMod (p ^ j))‖ ^ 2) /
          (Xchars p j).card ≤ K * (1 + Real.log (V₂ / V₁)) := by
  obtain ⟨Cl, hline⟩ := line_bound E F hF
  obtain ⟨Ct, Pt, htail⟩ := tail s c₁ c₂ (1 / 2) 1 hs hc ⟨by norm_num, by norm_num⟩
  set Cl' := max Cl 0
  set Ct' := max Ct 0
  refine ⟨3 * Cl' * (1 + 2 * Ct'), by positivity, max Pt 3, fun p hpf hP j hj hsc V₁ V₂ h1 h12 hQ
    S hS ω hω => ?_⟩
  have hpp := hpf.out
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hP
  have hp2 : p ≠ 2 := by omega
  have hpt : Pt ≤ p := le_trans (le_max_left _ _) hP
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hlogV : 0 ≤ Real.log (V₂ / V₁) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hline' : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl' * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)) := by
    intro a b ha hb H H' hH hHH
    refine (hline a b ha hb H H' hH hHH).trans ?_
    have : 0 ≤ (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)) := by
      have : 0 ≤ Real.log (H' / H) :=
        Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
      positivity
    have e : ∀ c : ℝ, c * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 *
        (1 + Real.log (H' / H)) = c * ((a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 *
        (1 + Real.log (H' / H))) := fun c => by ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  have hA : ∀ i : ℕ, j - 1 ≤ i → i ≤ j →
      ∑ n ∈ S, ∑ m ∈ S, ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) *
        (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0) ≤
        Cl' * (1 + Real.log (V₂ / V₁)) * (1 + 2 * Ct') := by
    intro i hi1 hi2
    have hQi : V₂ ^ 8 ≤ (p : ℝ) ^ i :=
      hQ.trans (pow_le_pow_right₀ hp1.le hi1)
    have hij : (1 / 2 : ℝ) * j ≤ i := by
      have : j ≤ 2 * i := by omega
      have : (j : ℝ) ≤ 2 * i := by exact_mod_cast this
      linarith
    have hij' : (i : ℝ) ≤ 1 * j := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hi2
      linarith
    have ht := htail p hpt j i hsc hij hij' 1 le_rfl
    have ht' : (∑ ab ∈ (Finset.Icc 1 (p ^ i) ×ˢ Finset.Icc 1 (p ^ i)).filter (fun ab =>
            Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧ (1 : ℝ) < (ab.1 * ab.2 : ℝ) ∧
              (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)),
          ((ab.1.divisors.card : ℝ) ^ 2 * (ab.2.divisors.card : ℝ) ^ 2 *
            (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2))) ≤ 2 * Ct' := by
      refine ht.trans ?_
      have hpw : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by norm_num)
      rw [Real.one_rpow]
      have : Ct * (1 + (p : ℝ) ^ (-(1 / 4 : ℝ))) ≤ Ct' * (1 + (p : ℝ) ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      nlinarith [le_max_right Ct 0]
    exact pair_bound F p i S V₁ V₂ h1 h12 hS hQi Cl' hline' (2 * Ct') ht'
  -- expand and compare
  have hx : ∀ n, ‖lam F n / Real.sqrt n * ω n‖ ≤ ‖lam F n‖ / Real.sqrt n := fun n => by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) (hω n)
  have hexp := ms_expand p j hp2 hj S (fun n hn => (hS n hn).2.2)
    (fun n => lam F n / Real.sqrt n * ω n)
  have hcard : ((Xchars p j).card : ℝ) = (p : ℝ) ^ (j - 2) * (p - 1) := by
    rw [(Xchars_facts p hp2 j hj).1]; push_cast [Nat.cast_sub hpp.one_le]; ring
  have hX0 : (0 : ℝ) < (p : ℝ) ^ (j - 2) * (p - 1) := by
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  rw [hcard, div_le_iff₀ hX0]
  refine hexp.trans ?_
  set A : ℕ → ℝ := fun i => ∑ n ∈ S, ∑ m ∈ S, ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) *
        (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0)
  have hpow : (p : ℝ) ^ (j - 1) = p * (p : ℝ) ^ (j - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hstep : ∑ n ∈ S, ∑ m ∈ S, ‖lam F n / Real.sqrt n * ω n‖ * ‖lam F m / Real.sqrt m * ω m‖ *
      ((if uN p j n * (uN p j m)⁻¹ ∈ Delta p j then (p : ℝ) ^ (j - 1) else 0) +
        (if uN p j n * (uN p j m)⁻¹ ∈ FourierAux.Hj p j then (p : ℝ) ^ (j - 2) else 0)) ≤
      (p : ℝ) ^ (j - 1) * A j + (p : ℝ) ^ (j - 2) * A (j - 1) := by
    simp only [A, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => ?_
    have hn' := (hS n hn).2.2
    have hm' := (hS m hm).2.2
    have hxx : ‖lam F n / Real.sqrt n * ω n‖ * ‖lam F m / Real.sqrt m * ω m‖ ≤
        ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) :=
      mul_le_mul (hx n) (hx m) (norm_nonneg _) (by positivity)
    have h0 : 0 ≤ ‖lam F n / Real.sqrt n * ω n‖ * ‖lam F m / Real.sqrt m * ω m‖ := by positivity
    have h0' : 0 ≤ ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) := by positivity
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ (j - 1) := by positivity
    have hp0' : (0 : ℝ) ≤ (p : ℝ) ^ (j - 2) := by positivity
    rw [mul_add]
    refine add_le_add ?_ ?_
    · split_ifs with h1 h2 h2
      · nlinarith
      · exact absurd (cond_Delta p j n m hn' hm' h1) h2
      · simp; positivity
      · simp
    · split_ifs with h1 h2 h2
      · nlinarith
      · exact absurd (cond_Hj p j n m hn' hm' h1) h2
      · simp; positivity
      · simp
  refine hstep.trans ?_
  have hAj := hA j (by omega) le_rfl
  have hAj1 := hA (j - 1) le_rfl (by omega)
  have hA0 : ∀ i, 0 ≤ A i := fun i => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  set B := Cl' * (1 + Real.log (V₂ / V₁)) * (1 + 2 * Ct')
  have hB : 0 ≤ B := by positivity
  rw [hpow]
  have hq0 : (0 : ℝ) ≤ (p : ℝ) ^ (j - 2) := by positivity
  have : (p : ℝ) * (p : ℝ) ^ (j - 2) * A j + (p : ℝ) ^ (j - 2) * A (j - 1) ≤
      (p : ℝ) ^ (j - 2) * (p * B + B) := by
    have := mul_le_mul_of_nonneg_left hAj (show (0 : ℝ) ≤ p * (p : ℝ) ^ (j - 2) by positivity)
    have := mul_le_mul_of_nonneg_left hAj1 hq0
    nlinarith
  refine this.trans ?_
  have hp' : (p : ℝ) + 1 ≤ 3 * (p - 1) := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have e : 3 * Cl' * (1 + 2 * Ct') * (1 + Real.log (V₂ / V₁)) = 3 * B := by simp only [B]; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hp' (mul_nonneg hq0 hB)]

end MixU


namespace MixM

lemma sum_psi' {q : ℕ} [NeZero q] (k : ZMod q) :
    ∑ b : ZMod q, ZMod.stdAddChar (b * k) = if k = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  split_ifs <;> simp

variable (p : ℕ) [hpf : Fact p.Prime]

/-- an element of `ZMod (p^r)` whose image in `ZMod p` is nonzero is a unit -/
lemma isUnit_of_cast_ne_zero (r : ℕ) (hr : 1 ≤ r) (a : ZMod (p ^ r))
    (h : ((a.cast : ZMod p)) ≠ 0) : IsUnit a := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right r ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpf.out]
  intro hd
  apply h
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact hd

/-- at most two square roots modulo `p^r` for odd `p` -/
lemma card_sqrt_le (hp : p ≠ 2) (r : ℕ) (hr : 1 ≤ r) (c : (ZMod (p ^ r))ˣ) :
    (Finset.univ.filter (fun y : (ZMod (p ^ r))ˣ => y ^ 2 = c)).card ≤ 2 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  by_cases hex : ∃ y₀ : (ZMod (p ^ r))ˣ, y₀ ^ 2 = c
  · obtain ⟨y₀, hy₀⟩ := hex
    have hsub : Finset.univ.filter (fun y : (ZMod (p ^ r))ˣ => y ^ 2 = c) ⊆ {y₀, -y₀} := by
      intro y hy
      have hy2 := (Finset.mem_filter.mp hy).2
      set φ := ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)
      have hprod : ((y : ZMod (p ^ r)) - y₀) * ((y : ZMod (p ^ r)) + y₀) = 0 := by
        have : (y : ZMod (p ^ r)) ^ 2 = (y₀ : ZMod (p ^ r)) ^ 2 := by
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hy2, hy₀]
        linear_combination this
      have hφy : φ (y : ZMod (p ^ r)) ≠ 0 := by
        intro h0
        have := (y.isUnit.map φ)
        rw [h0] at this; exact not_isUnit_zero this
      by_cases h1 : φ ((y : ZMod (p ^ r)) - y₀) = 0
      · by_cases h2 : φ ((y : ZMod (p ^ r)) + y₀) = 0
        · exfalso
          have h3 : φ (2 * (y : ZMod (p ^ r))) = 0 := by
            have : 2 * (y : ZMod (p ^ r)) = ((y : ZMod (p ^ r)) - y₀) + ((y : ZMod (p ^ r)) + y₀) := by
              ring
            rw [this, map_add, h1, h2, add_zero]
          rw [map_mul, map_ofNat] at h3
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h
            have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
            have := (Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_two).mp this
            exact hp this
          exact hφy ((mul_eq_zero.mp h3).resolve_left h2ne)
        · have hu := isUnit_of_cast_ne_zero p r hr _ h2
          have : (y : ZMod (p ^ r)) - y₀ = 0 := by
            have := hprod; rwa [hu.mul_left_eq_zero] at this
          have : y = y₀ := Units.ext (sub_eq_zero.mp this)
          simp [this]
      · have hu := isUnit_of_cast_ne_zero p r hr _ h1
        have : (y : ZMod (p ^ r)) + y₀ = 0 := by
          have := hprod; rwa [hu.mul_right_eq_zero] at this
        have : y = -y₀ := Units.ext (by rw [Units.val_neg]; exact eq_neg_of_add_eq_zero_left this)
        simp [this]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · push_neg at hex
    rw [Finset.filter_false_of_mem fun y _ => hex y]; simp

end MixM

namespace MixM

variable (p : ℕ) [hpf : Fact p.Prime]

lemma card_fiber_units (r j : ℕ) (hr : 1 ≤ r) (hrj : r ≤ j) (y : (ZMod (p ^ r))ˣ) :
    (Finset.univ.filter (fun x : (ZMod (p ^ j))ˣ =>
      ZMod.unitsMap (pow_dvd_pow p hrj) x = y)).card = p ^ (j - r) := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  set f := ZMod.unitsMap (pow_dvd_pow p hrj) (n := p ^ r) (m := p ^ j)
  have hsurj : Function.Surjective f := ZMod.unitsMap_surjective _
  have heq : ∀ y' : (ZMod (p ^ r))ˣ, (Finset.univ.filter (fun x => f x = y')).card =
      (Finset.univ.filter (fun x => f x = y)).card := fun y' =>
    MonoidHom.card_fiber_eq_of_mem_range f (hsurj y') (hsurj y)
  have htot : Fintype.card (ZMod (p ^ j))ˣ =
      Fintype.card (ZMod (p ^ r))ˣ * (Finset.univ.filter (fun x => f x = y)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp_rw [heq]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, Nat.totient_prime_pow hpf.out (by omega),
    Nat.totient_prime_pow hpf.out (by omega)] at htot
  have hp1 : 0 < p - 1 := by have := hpf.out.two_le; omega
  have e : p ^ (j - 1) = p ^ (r - 1) * p ^ (j - r) := by rw [← pow_add]; congr 1; omega
  rw [e, mul_assoc, mul_comm (p ^ (j - r)), ← mul_assoc] at htot
  have hpos : 0 < p ^ (r - 1) * (p - 1) := Nat.mul_pos (pow_pos hpf.out.pos _) hp1
  have := Nat.eq_of_mul_eq_mul_left hpos htot
  exact this.symm

end MixM

namespace MixM

variable (p : ℕ) [hpf : Fact p.Prime]

lemma cast_zero_of_pow_mul (m r : ℕ) (a : ZMod (p ^ (m + r)))
    (h : ((p ^ m : ℕ) : ZMod (p ^ (m + r))) * a = 0) :
    ((a.cast : ZMod (p ^ r))) = 0 := by
  haveI : NeZero (p ^ (m + r)) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have h' : p ^ m * p ^ r ∣ p ^ m * a.val := by rw [← pow_add]; exact h
  have h2 : p ^ r ∣ a.val := Nat.dvd_of_mul_dvd_mul_left (pow_pos hpf.out.pos m) h'
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact h2

lemma cast_zero_of_pow_mul' (j m r : ℕ) (hjmr : j = m + r) (a : ZMod (p ^ j))
    (h : ((p ^ m : ℕ) : ZMod (p ^ j)) * a = 0) : ((a.cast : ZMod (p ^ r))) = 0 := by
  subst hjmr; exact cast_zero_of_pow_mul p m r a h

/-- **Kloosterman bound** modulo `p^j`, `j ≥ 2`, `p` odd: `|K(c; p^j)| ≤ 2 p^{⌈j/2⌉}` -/
lemma kloost (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) (c : (ZMod (p ^ j))ˣ) :
    ‖∑ x : (ZMod (p ^ j))ˣ, ZMod.stdAddChar ((x : ZMod (p ^ j)) + (c : ZMod (p ^ j)) *
      ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)))‖ ≤ 2 * (p : ℝ) ^ (j - j / 2) := by
  set m := j - j / 2
  set r := j / 2
  have hmr : j = m + r := by omega
  have hr1 : 1 ≤ r := by omega
  have h2m : j ≤ 2 * m := by omega
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  set Ψ := (ZMod.stdAddChar : AddChar (ZMod (p ^ j)) ℂ)
  set f : (ZMod (p ^ j))ˣ → ℂ := fun x => Ψ ((x : ZMod (p ^ j)) + (c : ZMod (p ^ j)) * ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)))
  set k : (ZMod (p ^ j))ˣ → ZMod (p ^ j) := fun x =>
    ((p ^ m : ℕ) : ZMod (p ^ j)) * ((x : ZMod (p ^ j)) - (c : ZMod (p ^ j)) * ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)))
  have hnil : ∀ z : ZMod (p ^ j), (((p ^ m : ℕ) : ZMod (p ^ j)) * z) ^ 2 = 0 := by
    intro z
    have : ((p ^ m : ℕ) : ZMod (p ^ j)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p (by omega)
    rw [mul_pow, this, zero_mul]
  -- the units `1 + p^m z`
  have hunit : ∀ z : ZMod (p ^ j), (1 + ((p ^ m : ℕ) : ZMod (p ^ j)) * z) * (1 - ((p ^ m : ℕ) : ZMod (p ^ j)) * z) = 1 := by
    intro z; have := hnil z; linear_combination -this
  let h : ZMod (p ^ j) → (ZMod (p ^ j))ˣ := fun z => ⟨1 + ((p ^ m : ℕ) : ZMod (p ^ j)) * z,
    1 - ((p ^ m : ℕ) : ZMod (p ^ j)) * z, hunit z, by rw [mul_comm]; exact hunit z⟩
  have hf : ∀ z x, f (x * h z) = f x * Ψ (z * k x) := by
    intro z x
    simp only [f, k, h, Units.val_mul, mul_inv_rev, Units.inv_mk]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    have hx : (x : ZMod (p ^ j)) * ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) = 1 := Units.mul_inv x
    have := hnil z
    ring
  have hK : ∑ x : (ZMod (p ^ j))ˣ, f x = ∑ x ∈ Finset.univ.filter (fun x => k x = 0), f x := by
    have hq0 : ((p ^ j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (p ^ j))
    apply mul_left_cancel₀ hq0
    have e1 : ((p ^ j : ℕ) : ℂ) * ∑ x : (ZMod (p ^ j))ˣ, f x = ∑ z : ZMod (p ^ j), ∑ x : (ZMod (p ^ j))ˣ, f (x * h z) := by
      have : ∀ z : ZMod (p ^ j), ∑ x : (ZMod (p ^ j))ˣ, f (x * h z) = ∑ x : (ZMod (p ^ j))ˣ, f x := fun z =>
        Equiv.sum_comp (Equiv.mulRight (h z)) f
      rw [Finset.sum_congr rfl fun z _ => this z, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul]
    rw [e1]
    rw [Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => hf z x]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm]
    rw [Finset.sum_congr rfl fun x _ => by rw [sum_psi']]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hK]
  refine (norm_sum_le _ _).trans ?_
  have hf1 : ∀ x, ‖f x‖ = 1 := fun x => by
    simp only [f, Ψ, ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  simp_rw [hf1, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- count the `x` with `k x = 0`
  have hd : p ^ r ∣ p ^ j := pow_dvd_pow p (by omega)
  set u := ZMod.unitsMap hd
  have hsub : Finset.univ.filter (fun x => k x = 0) ⊆
      Finset.univ.filter (fun x : (ZMod (p ^ j))ˣ => (u x) ^ 2 = u c) := by
    intro x hx
    have hx0 := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcast := cast_zero_of_pow_mul' p j m r hmr _ hx0
    set φ := ZMod.castHom hd (ZMod (p ^ r))
    have hφ : ∀ y : ZMod (p ^ j), (y.cast : ZMod (p ^ r)) = φ y := fun y => rfl
    rw [hφ, map_sub, map_mul] at hcast
    have hxi : φ (x : ZMod (p ^ j)) * φ ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hux : ((u x : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = φ (x : ZMod (p ^ j)) := rfl
    have huc : ((u c : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = φ (c : ZMod (p ^ j)) := rfl
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hux, huc]
    have e : φ (x : ZMod (p ^ j)) = φ (c : ZMod (p ^ j)) * φ ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) :=
      sub_eq_zero.mp hcast
    calc φ (x : ZMod (p ^ j)) ^ 2 = φ (x : ZMod (p ^ j)) * (φ (c : ZMod (p ^ j)) *
          φ ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j))) := by rw [sq, ← e]
      _ = φ (c : ZMod (p ^ j)) * (φ (x : ZMod (p ^ j)) *
          φ ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j))) := by ring
      _ = φ (c : ZMod (p ^ j)) := by rw [hxi, mul_one]
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
  set roots := Finset.univ.filter (fun y : (ZMod (p ^ r))ˣ => y ^ 2 = u c)
  have hcount : (Finset.univ.filter (fun x : (ZMod (p ^ j))ˣ => (u x) ^ 2 = u c)).card =
      ∑ y ∈ roots, (Finset.univ.filter (fun x : (ZMod (p ^ j))ˣ => u x = y)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := u) (t := roots) (fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)]
    refine Finset.sum_congr rfl fun y hy => ?_
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact (Finset.mem_filter.mp hy).2, h⟩
  rw [hcount, Finset.sum_congr rfl fun y _ => card_fiber_units p r j hr1 (by omega) y,
    Finset.sum_const, smul_eq_mul, show j - r = m by omega]
  have := card_sqrt_le p hp r hr1 (u c)
  push_cast
  have hpm : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
  have : (roots.card : ℝ) ≤ 2 := by exact_mod_cast this
  nlinarith

end MixM

namespace MixM

variable (p : ℕ) [hpf : Fact p.Prime]

/-- the sum of `Ψ(y)` over a coset of `Hj` vanishes -/
lemma sum_Hj_coset (j : ℕ) (hj : 2 ≤ j) (v : (ZMod (p ^ j))ˣ) :
    ∑ y ∈ Finset.univ.filter (fun y : (ZMod (p ^ j))ˣ => v * y ∈ FourierAux.Hj p j),
      ZMod.stdAddChar (y : ZMod (p ^ j)) = 0 := by
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  set n : ZMod (p ^ j) := ((p ^ (j - 1) : ℕ) : ZMod (p ^ j))
  have hn2 : ∀ t : ZMod (p ^ j), (n * t) ^ 2 = 0 := by
    intro t
    have : n ^ 2 = 0 := by
      simp only [n]; rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p (by omega)
    rw [mul_pow, this, zero_mul]
  have hunit : ∀ t : ZMod (p ^ j), (1 + n * t) * (1 - n * t) = 1 := by
    intro t; have := hn2 t; linear_combination -this
  let h : ZMod (p ^ j) → (ZMod (p ^ j))ˣ := fun t => ⟨1 + n * t, 1 - n * t, hunit t,
    by rw [mul_comm]; exact hunit t⟩
  -- `h t ∈ Hj`
  have hHj : ∀ t, h t ∈ FourierAux.Hj p j := by
    intro t
    show redUnits p j (h t) ∈ Delta p (j - 1)
    have : redUnits p j (h t) = 1 := by
      apply Units.ext
      show ((1 + n * t : ZMod (p ^ j)).cast : ZMod (p ^ (j - 1))) = 1
      have hd : p ^ (j - 1) ∣ p ^ j := pow_dvd_pow p (Nat.sub_le j 1)
      rw [show ((1 + n * t : ZMod (p ^ j)).cast : ZMod (p ^ (j - 1))) =
        ZMod.castHom hd (ZMod (p ^ (j - 1))) (1 + n * t) from rfl, map_add, map_one, map_mul]
      have : ZMod.castHom hd (ZMod (p ^ (j - 1))) n = 0 := by
        simp only [n, map_natCast]; exact ZMod.natCast_self _
      rw [this, zero_mul, add_zero]
    rw [this]; exact one_mem _
  set A := Finset.univ.filter (fun y : (ZMod (p ^ j))ˣ => v * y ∈ FourierAux.Hj p j)
  have hq0 : ((p ^ j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (p ^ j))
  apply mul_left_cancel₀ hq0
  rw [mul_zero]
  have e1 : ((p ^ j : ℕ) : ℂ) * ∑ y ∈ A, ZMod.stdAddChar (y : ZMod (p ^ j)) =
      ∑ t : ZMod (p ^ j), ∑ y ∈ A, ZMod.stdAddChar ((y * h t : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) := by
    have : ∀ t, ∑ y ∈ A, ZMod.stdAddChar ((y * h t : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) =
        ∑ y ∈ A, ZMod.stdAddChar (y : ZMod (p ^ j)) := by
      intro t
      refine Finset.sum_nbij' (fun y => y * h t) (fun y => y * (h t)⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        have := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← mul_assoc]; exact mul_mem this (hHj t)⟩
      · intro y hy
        have := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← mul_assoc]; exact mul_mem this (inv_mem (hHj t))⟩
      · intro y _; simp
      · intro y _; simp
      · intro y _; rfl
    rw [Finset.sum_congr rfl fun t _ => this t, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  rw [e1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  have e2 : ∀ t, ZMod.stdAddChar ((y * h t : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) =
      ZMod.stdAddChar (y : ZMod (p ^ j)) * ZMod.stdAddChar (t * (n * (y : ZMod (p ^ j)))) := by
    intro t
    rw [← AddChar.map_add_eq_mul]; congr 1
    simp only [h, Units.val_mul]; ring
  rw [Finset.sum_congr rfl fun t _ => e2 t, ← Finset.mul_sum, sum_psi']
  rw [if_neg, mul_zero]
  intro h0
  -- `p^{j-1} y = 0` forces `y` to be a nonunit
  have hu := y.isUnit
  have : n = 0 := by
    have := congrArg (· * ((y⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j))) h0
    simp only [zero_mul, mul_assoc, Units.mul_inv, mul_one] at this
    exact this
  simp only [n] at this
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (pow_pos hpf.out.pos _) this
  have := (Nat.pow_le_pow_iff_right hpf.out.one_lt).mp this
  omega

end MixM

namespace MixM

variable (p : ℕ) [hpf : Fact p.Prime]

/-- the averaged square of Gauss sums -/
lemma gauss_avg (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) (u : (ZMod (p ^ j))ˣ) :
    ‖∑ χ ∈ Xchars p j, χ (u : ZMod (p ^ j)) * tau χ ^ 2‖ ≤
      2 * (p - 1) * (p : ℝ) ^ (j - 1) * (p : ℝ) ^ (j - j / 2) := by
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  set Ψ := (ZMod.stdAddChar : AddChar (ZMod (p ^ j)) ℂ)
  have htau : ∀ χ : DirichletCharacter ℂ (p ^ j),
      tau χ = ∑ x : (ZMod (p ^ j))ˣ, χ (x : ZMod (p ^ j)) * Ψ (x : ZMod (p ^ j)) := by
    intro χ
    unfold tau gaussSum
    have := FourierAux.sum_units_eq χ (fun a => Ψ a)
    calc ∑ a, χ a * ZMod.stdAddChar a = ∑ a, Ψ a * χ a :=
          Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = ∑ b : (ZMod (p ^ j))ˣ, Ψ b * χ b := this.symm
      _ = _ := Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hexp : ∑ χ ∈ Xchars p j, χ (u : ZMod (p ^ j)) * tau χ ^ 2 =
      ∑ x : (ZMod (p ^ j))ˣ, ∑ y : (ZMod (p ^ j))ˣ, Ψ (x : ZMod (p ^ j)) * Ψ (y : ZMod (p ^ j)) *
        ∑ χ ∈ Xchars p j, χ ((u * x * y : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) := by
    simp_rw [htau, sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp only [Units.val_mul, map_mul]; ring
  rw [hexp]
  simp_rw [FourierAux.sum_Xchars hp j hj, mul_sub, Finset.sum_sub_distrib]
  -- the `Hj` part vanishes
  have hH : ∀ x : (ZMod (p ^ j))ˣ, ∑ y : (ZMod (p ^ j))ˣ, Ψ (x : ZMod (p ^ j)) * Ψ (y : ZMod (p ^ j)) *
      (if u * x * y ∈ FourierAux.Hj p j then ((p : ℂ) ^ (j - 2)) else 0) = 0 := by
    intro x
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have := sum_Hj_coset p j hj (u * x)
    calc _ = ∑ a ∈ Finset.univ.filter (fun a : (ZMod (p ^ j))ˣ => u * x * a ∈ FourierAux.Hj p j),
          (Ψ (x : ZMod (p ^ j)) * (p : ℂ) ^ (j - 2)) * Ψ (a : ZMod (p ^ j)) :=
          Finset.sum_congr rfl fun a _ => by ring
      _ = (Ψ (x : ZMod (p ^ j)) * (p : ℂ) ^ (j - 2)) *
          ∑ a ∈ Finset.univ.filter (fun a : (ZMod (p ^ j))ˣ => u * x * a ∈ FourierAux.Hj p j),
            Ψ (a : ZMod (p ^ j)) := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [show (∑ a ∈ Finset.univ.filter (fun a : (ZMod (p ^ j))ˣ =>
            u * x * a ∈ FourierAux.Hj p j), Ψ (a : ZMod (p ^ j))) = 0 from this, mul_zero]
  rw [Finset.sum_congr rfl fun x _ => hH x, Finset.sum_const_zero, sub_zero]
  set ΔF := (Delta p j : Set (ZMod (p ^ j))ˣ).toFinset
  have hD : ∀ x : (ZMod (p ^ j))ˣ, ∑ y : (ZMod (p ^ j))ˣ, Ψ (x : ZMod (p ^ j)) * Ψ (y : ZMod (p ^ j)) *
      (if u * x * y ∈ Delta p j then ((p : ℂ) ^ (j - 1)) else 0) =
      (p : ℂ) ^ (j - 1) * ∑ η ∈ ΔF, Ψ ((x : ZMod (p ^ j)) +
        ((η * u⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j))) := by
    intro x
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_nbij' (fun y => u * x * y) (fun η => (u * x)⁻¹ * η) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [ΔF, Set.mem_toFinset, SetLike.mem_coe]
      exact (Finset.mem_filter.mp hy).2
    · intro η hη
      simp only [ΔF, Set.mem_toFinset, SetLike.mem_coe] at hη
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← mul_assoc, mul_inv_cancel, one_mul]; exact hη
    · intro y _; simp [mul_assoc]
    · intro η _; simp [mul_assoc]
    · intro y _
      rw [← AddChar.map_add_eq_mul, mul_comm]
      congr 2
      have hx : ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * (x : ZMod (p ^ j)) = 1 := Units.inv_mul x
      have hu : ((u⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * (u : ZMod (p ^ j)) = 1 := Units.inv_mul u
      simp only [Units.val_mul]
      linear_combination (-(y : ZMod (p ^ j))) * hu + (-(y : ZMod (p ^ j)) *
        ((u⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * (u : ZMod (p ^ j))) * hx
  rw [Finset.sum_congr rfl fun x _ => hD x, ← Finset.mul_sum, Finset.sum_comm, norm_mul,
    norm_pow, Complex.norm_natCast]
  have hcard : (ΔF.card : ℝ) = p - 1 := by
    have := FourierAux.card_Delta_finset (p := p) j (by omega)
    have h' : ((ΔF.card : ℕ) : ℂ) = ((p - 1 : ℝ) : ℂ) := by rw [this]; push_cast; ring
    exact_mod_cast h'
  have hk : ‖∑ η ∈ ΔF, ∑ x : (ZMod (p ^ j))ˣ, Ψ ((x : ZMod (p ^ j)) +
      ((η * u⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)))‖ ≤
      (p - 1) * (2 * (p : ℝ) ^ (j - j / 2)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ η ∈ ΔF, ‖∑ x : (ZMod (p ^ j))ˣ, Ψ ((x : ZMod (p ^ j)) +
          ((η * u⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * ((x⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)))‖
        ≤ ∑ _η ∈ ΔF, 2 * (p : ℝ) ^ (j - j / 2) :=
          Finset.sum_le_sum fun η _ => kloost p hp j hj (η * u⁻¹)
      _ = (p - 1) * (2 * (p : ℝ) ^ (j - j / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ (j - 1) := by positivity
  calc (p : ℝ) ^ (j - 1) * ‖_‖ ≤ (p : ℝ) ^ (j - 1) * ((p - 1) * (2 * (p : ℝ) ^ (j - j / 2))) :=
        mul_le_mul_of_nonneg_left hk hp0
    _ = _ := by ring


end MixM


namespace MixE

/-- `Σ_{k=1}^{K} k^{-α} ≤ K^{1-α}/(1-α)` -/
lemma sum_rpow_neg_le (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-α) ≤ (K : ℝ) ^ (1 - α) / (1 - α) := by
  induction K with
  | zero => simp [Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hK1 : (0 : ℝ) < K + 1 := by linarith
    -- `K^{1-α}(K+1)^α ≤ K + α`
    have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - α) (w₂ := α)
      (p₁ := K) (p₂ := K + 1) (by linarith) h0 hK hK1.le (by ring)
    have key : (K : ℝ) ^ (1 - α) / (1 - α) + ((K : ℝ) + 1) ^ (-α) ≤
        ((K : ℝ) + 1) ^ (1 - α) / (1 - α) := by
      have hpos : 0 < ((K : ℝ) + 1) ^ α := Real.rpow_pos_of_pos hK1 α
      have e1 : ((K : ℝ) + 1) ^ (1 - α) = ((K : ℝ) + 1) * ((K : ℝ) + 1) ^ (-α) := by
        rw [Real.rpow_sub hK1, Real.rpow_one, Real.rpow_neg hK1.le, div_eq_mul_inv]
      have e2 : ((K : ℝ) + 1) ^ (-α) = (((K : ℝ) + 1) ^ α)⁻¹ := Real.rpow_neg hK1.le α
      rw [e1, e2, div_add' _ _ _ (by linarith : (1 - α) ≠ 0), div_le_div_iff_of_pos_right (by linarith)]
      have : (K : ℝ) ^ (1 - α) ≤ (K + α) * (((K : ℝ) + 1) ^ α)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
      nlinarith [inv_pos.mpr hpos]
    push_cast at ih ⊢
    linarith

end MixE

namespace MixE

/-- a sum over a residue class with a power-type bound -/
lemma class_sum (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (Q : ℕ) (hQ : 1 ≤ Q) (r : ℕ) (Y₀ : ℝ)
    (hY : 1 ≤ Y₀) (T : ℕ) (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l)
    (hfb : ∀ l : ℕ, Y₀ < l → f l ≤ (l : ℝ) ^ (-α)) :
    ∑ l ∈ (Finset.Icc 1 T).filter (fun l => l % Q = r % Q ∧ Y₀ < l), f l ≤
      Y₀ ^ (-α) + (Q : ℝ) ^ (-α) * ((T / Q : ℕ) : ℝ) ^ (1 - α) / (1 - α) := by
  set A := (Finset.Icc 1 T).filter (fun l => l % Q = r % Q ∧ Y₀ < l)
  rw [← Finset.sum_filter_add_sum_filter_not A (fun l => l < Q)]
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine add_le_add ?_ ?_
  · -- at most one small element
    have hsub : A.filter (fun l => l < Q) ⊆ {r % Q} := by
      intro l hl
      obtain ⟨hlA, hlQ⟩ := Finset.mem_filter.mp hl
      obtain ⟨-, hmod, -⟩ := Finset.mem_filter.mp hlA
      rw [Nat.mod_eq_of_lt hlQ] at hmod
      exact Finset.mem_singleton.mpr hmod
    calc ∑ l ∈ A.filter (fun l => l < Q), f l
        ≤ ∑ l ∈ A.filter (fun l => l < Q), (Y₀ : ℝ) ^ (-α) := by
          refine Finset.sum_le_sum fun l hl => ?_
          obtain ⟨hlA, -⟩ := Finset.mem_filter.mp hl
          obtain ⟨-, -, hY'⟩ := Finset.mem_filter.mp hlA
          exact (hfb l hY').trans (Real.rpow_le_rpow_of_nonpos (by linarith) hY'.le (by linarith))
      _ = (A.filter (fun l => l < Q)).card * Y₀ ^ (-α) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * Y₀ ^ (-α) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := Finset.card_le_card hsub
          simp at this; exact_mod_cast this
      _ = Y₀ ^ (-α) := one_mul _
  · set B := A.filter (fun l => ¬ l < Q)
    have hB : ∀ l ∈ B, 1 ≤ l / Q ∧ l / Q ≤ T / Q ∧ (l : ℝ) ≥ ((l / Q : ℕ) : ℝ) * Q ∧ Y₀ < l := by
      intro l hl
      obtain ⟨hlA, hlQ⟩ := Finset.mem_filter.mp hl
      obtain ⟨hlI, -, hY'⟩ := Finset.mem_filter.mp hlA
      push_neg at hlQ
      refine ⟨Nat.div_pos hlQ (by omega), Nat.div_le_div_right (Finset.mem_Icc.mp hlI).2, ?_, hY'⟩
      exact_mod_cast Nat.div_mul_le_self l Q
    have hinj : Set.InjOn (fun l => l / Q) B := by
      intro l hl l' hl' h
      have m1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2.1
      have m2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl').1).2.1
      have e1 := Nat.div_add_mod l Q
      have e2 := Nat.div_add_mod l' Q
      simp only at h
      rw [h, m1] at e1; rw [m2] at e2
      omega
    calc ∑ l ∈ B, f l ≤ ∑ l ∈ B, (Q : ℝ) ^ (-α) * ((l / Q : ℕ) : ℝ) ^ (-α) := by
          refine Finset.sum_le_sum fun l hl => ?_
          obtain ⟨h1', -, h3, hY'⟩ := hB l hl
          refine (hfb l hY').trans ?_
          rw [← Real.mul_rpow (by positivity) (by positivity), mul_comm]
          have hk1 : (1 : ℝ) ≤ (l / Q : ℕ) := by exact_mod_cast h1'
          have hpos : (0 : ℝ) < ((l / Q : ℕ) : ℝ) * Q := by positivity
          exact Real.rpow_le_rpow_of_nonpos hpos h3 (by linarith)
      _ = (Q : ℝ) ^ (-α) * ∑ k ∈ B.image (fun l => l / Q), (k : ℝ) ^ (-α) := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ (Q : ℝ) ^ (-α) * ∑ k ∈ Finset.Icc 1 (T / Q), (k : ℝ) ^ (-α) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun _ _ _ => by positivity) (by positivity)
          intro k hk
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨h1', h2', -, -⟩ := hB l hl
          exact Finset.mem_Icc.mpr ⟨h1', h2'⟩
      _ ≤ (Q : ℝ) ^ (-α) * (((T / Q : ℕ) : ℝ) ^ (1 - α) / (1 - α)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_le α h0 h1 _) (by positivity)
      _ = _ := by ring

end MixE

namespace MixU

variable {M : ℕ} [NeZero M] (F : Newform M 2)

lemma pair_bound2 (p i : ℕ) [hpf : Fact p.Prime] (S₁ S₂ : Finset ℕ) (U Y₀ : ℝ) (hU : 2 ≤ U)
    (hS₁ : ∀ n ∈ S₁, U / 2 < n ∧ (n : ℝ) ≤ Y₀ ∧ ¬ p ∣ n)
    (hS₂ : ∀ n ∈ S₂, 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ U ∧ ¬ p ∣ n)
    (hYQ : Y₀ ≤ (p : ℝ) ^ i) (hUQ : U ≤ (p : ℝ) ^ i)
    (hQ : Y₀ * U ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)) (Cl : ℝ)
    (hline : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)))
    (Ct : ℝ)
    (htail : (∑ ab ∈ (Finset.Icc 1 (p ^ i) ×ˢ Finset.Icc 1 (p ^ i)).filter (fun ab =>
            Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧ (1 : ℝ) < (ab.1 * ab.2 : ℝ) ∧
              (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)),
          ((ab.1.divisors.card : ℝ) ^ 2 * (ab.2.divisors.card : ℝ) ^ 2 *
            (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2))) ≤ Ct) :
    ∑ n ∈ S₁, ∑ m ∈ S₂, ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) *
      (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0) ≤
      2 * Cl * (1 + Ct) := by
  classical
  have hpp := hpf.out
  have hCl : 0 ≤ Cl := by
    have h := hline 1 1 le_rfl le_rfl 1 1 le_rfl le_rfl
    have h0 : 0 ≤ ∑ l ∈ (Finset.Icc 1 ⌊(1 : ℝ)⌋₊).filter (fun l : ℕ => (1 : ℝ) ≤ (l : ℝ)),
        ‖lam F (1 * l) * lam F (1 * l)‖ / l := Finset.sum_nonneg fun _ _ => by positivity
    have e : Cl * ((Nat.divisors 1).card : ℝ) ^ 2 * ((Nat.divisors 1).card : ℝ) ^ 2 *
        (1 + Real.log (1 / 1)) = Cl := by simp
    linarith
  set f : ℕ → ℕ → ℝ := fun n m => ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m)
  have hf0 : ∀ n m, 0 ≤ f n m := fun n m => by positivity
  set cond : ℕ × ℕ → Prop := fun nm =>
    ∃ η ∈ Delta p i, (nm.1 : ZMod (p ^ i)) = η * (nm.2 : ZMod (p ^ i))
  set R := (S₁ ×ˢ S₂).filter cond
  have hL : ∑ n ∈ S₁, ∑ m ∈ S₂, f n m *
      (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0) =
      ∑ nm ∈ R, f nm.1 nm.2 := by
    rw [Finset.sum_filter, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun nm _ => ?_
    split_ifs <;> simp
  rw [hL]
  set φ : ℕ × ℕ → ℕ × ℕ := fun nm => (nm.1 / Nat.gcd nm.1 nm.2, nm.2 / Nat.gcd nm.1 nm.2)
  set T := ((Finset.Icc 1 (p ^ i)) ×ˢ (Finset.Icc 1 (p ^ i))).filter (fun ab =>
    Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧
      (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ))
  have hR : ∀ nm ∈ R, 1 ≤ nm.1 ∧ 1 ≤ nm.2 ∧ (U / 2 < nm.1 ∧ (nm.1 : ℝ) ≤ Y₀) ∧
      (1 ≤ (nm.2 : ℝ) ∧ (nm.2 : ℝ) ≤ U) ∧ ¬ p ∣ nm.1 ∧ ¬ p ∣ nm.2 ∧ cond nm := by
    intro nm hnm
    obtain ⟨hnm, hc⟩ := Finset.mem_filter.mp hnm
    obtain ⟨hn, hm⟩ := Finset.mem_product.mp hnm
    obtain ⟨a1, a2, a3⟩ := hS₁ _ hn
    obtain ⟨b1, b2, b3⟩ := hS₂ _ hm
    have : (1 : ℝ) ≤ nm.1 := by linarith
    exact ⟨by exact_mod_cast this, by exact_mod_cast b1, ⟨a1, a2⟩, ⟨b1, b2⟩, a3, b3, hc⟩
  have hmaps : ∀ nm ∈ R, φ nm ∈ T := by
    intro nm hnm
    obtain ⟨hn1, hm1, ⟨-, hn2⟩, ⟨-, hm2⟩, hpn, hpm, η, hη, hcong⟩ := hR nm hnm
    show (nm.1 / Nat.gcd nm.1 nm.2, nm.2 / Nat.gcd nm.1 nm.2) ∈ T
    set g := Nat.gcd nm.1 nm.2
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn1
    have hna : nm.1 = g * (nm.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hmb : nm.2 = g * (nm.2 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have ha1 : 1 ≤ nm.1 / g := Nat.div_pos (Nat.gcd_le_left _ hn1) hg
    have hb1 : 1 ≤ nm.2 / g := Nat.div_pos (Nat.gcd_le_right _ hm1) hg
    have hcop : Nat.Coprime (nm.1 / g) (nm.2 / g) := Nat.coprime_div_gcd_div_gcd hg
    have hpg : ¬ p ∣ g := fun h => hpn (h.trans (Nat.gcd_dvd_left _ _))
    have hpa : ¬ p ∣ nm.1 / g := fun h => hpn (hna ▸ dvd_mul_of_dvd_right h g)
    have hpb : ¬ p ∣ nm.2 / g := fun h => hpm (hmb ▸ dvd_mul_of_dvd_right h g)
    have hgu : IsUnit (g : ZMod (p ^ i)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact (((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpg).symm).pow_right i
    have htame : IsTame p i (((nm.1 / g : ℕ) : ℚ) / (nm.2 / g : ℕ)) := by
      refine tame_of p i _ _ hb1 hcop hpa hpb η hη ?_
      have h' : (g : ZMod (p ^ i)) * ((nm.1 / g : ℕ) : ZMod (p ^ i)) =
          (g : ZMod (p ^ i)) * ((η : ZMod (p ^ i)) * ((nm.2 / g : ℕ) : ZMod (p ^ i))) := by
        have e1 : ((nm.1 : ℕ) : ZMod (p ^ i)) = (g : ZMod (p ^ i)) * ((nm.1 / g : ℕ) : ZMod (p ^ i)) := by
          conv_lhs => rw [hna]
          push_cast; ring
        have e2 : ((nm.2 : ℕ) : ZMod (p ^ i)) = (g : ZMod (p ^ i)) * ((nm.2 / g : ℕ) : ZMod (p ^ i)) := by
          conv_lhs => rw [hmb]
          push_cast; ring
        rw [← e1, hcong, e2]; ring
      exact hgu.mul_left_cancel h'
    have hle1 : nm.1 / g ≤ nm.1 := Nat.div_le_self _ _
    have hle2 : nm.2 / g ≤ nm.2 := Nat.div_le_self _ _
    have hn' : (nm.1 : ℝ) ≤ (p : ℝ) ^ i := hn2.trans hYQ
    have hm' : (nm.2 : ℝ) ≤ (p : ℝ) ^ i := hm2.trans hUQ
    have hnQ : nm.1 ≤ p ^ i := by exact_mod_cast hn'
    have hmQ : nm.2 ≤ p ^ i := by exact_mod_cast hm'
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩,
      Finset.mem_Icc.mpr ⟨hb1, by omega⟩⟩, hcop, htame, ?_⟩
    have h1' : ((nm.1 / g : ℕ) : ℝ) ≤ Y₀ := (Nat.cast_le.mpr hle1).trans hn2
    have h2' : ((nm.2 / g : ℕ) : ℝ) ≤ U := (Nat.cast_le.mpr hle2).trans hm2
    calc ((nm.1 / g : ℕ) : ℝ) * ((nm.2 / g : ℕ) : ℝ) ≤ Y₀ * U :=
          mul_le_mul h1' h2' (Nat.cast_nonneg _) (by linarith)
      _ ≤ _ := hQ
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set D : ℕ → ℝ := fun a => (a.divisors.card : ℝ) ^ 2
  have hfib : ∀ ab ∈ T, ∑ nm ∈ R.filter (fun nm => φ nm = ab), f nm.1 nm.2 ≤
      2 * Cl * D ab.1 * D ab.2 * (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨hab1, -, -⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    set H : ℝ := max 1 (U / (2 * a))
    set H' : ℝ := U / b
    set G := (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ))
    have hsub : R.filter (fun nm => φ nm = (a, b)) ⊆ G.image (fun g => (g * a, g * b)) := by
      intro nm hnm
      obtain ⟨hnmR, hφ⟩ := Finset.mem_filter.mp hnm
      obtain ⟨hn1, hm1, ⟨hn0, hn2⟩, ⟨hm0, hm2⟩, -, -, -⟩ := hR nm hnmR
      have hφ1 : nm.1 / Nat.gcd nm.1 nm.2 = a := congrArg Prod.fst hφ
      have hφ2 : nm.2 / Nat.gcd nm.1 nm.2 = b := congrArg Prod.snd hφ
      set g := Nat.gcd nm.1 nm.2
      have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn1
      have hna : nm.1 = g * a := by rw [← hφ1, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      have hmb : nm.2 = g * b := by rw [← hφ2, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      refine Finset.mem_image.mpr ⟨g, ?_, Prod.ext hna.symm hmb.symm⟩
      have hgb : (g : ℝ) * b ≤ U := by
        have : ((g * b : ℕ) : ℝ) ≤ U := hmb ▸ hm2
        push_cast at this; exact this
      have hga' : U / 2 < (g : ℝ) * a := by
        have : U / 2 < ((g * a : ℕ) : ℝ) := hna ▸ hn0
        push_cast at this; exact this
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg, Nat.le_floor ?_⟩, ?_⟩
      · rw [le_div_iff₀ (by linarith)]; exact hgb
      · refine max_le (by exact_mod_cast hg) ?_
        rw [div_le_iff₀ (by positivity)]; linarith
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf0 _ _).trans ?_
    rw [Finset.sum_image (fun g _ g' _ h => by
      have := congrArg Prod.fst h
      exact Nat.eq_of_mul_eq_mul_right ha1 this)]
    have hterm : ∀ g ∈ G, f (g * a) (g * b) =
        ‖lam F (a * g) * lam F (b * g)‖ / g / Real.sqrt (a * b) := by
      intro g hg
      have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
      have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
      simp only [f]
      have hs : Real.sqrt ((g * a : ℕ) : ℝ) * Real.sqrt ((g * b : ℕ) : ℝ) =
          g * Real.sqrt (a * b) := by
        push_cast
        rw [← Real.sqrt_mul (by positivity), show (g : ℝ) * a * (g * b) = g ^ 2 * (a * b) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hg0.le]
      rw [norm_mul, mul_comm a g, mul_comm b g]
      rw [div_mul_div_comm, hs]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hsq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff_of_pos_right hsq]
    have hlab : 0 ≤ Real.log ((a : ℝ) * b) := Real.log_nonneg (by nlinarith)
    by_cases hHH : H ≤ H'
    · have hl := hline a b ha1 hb1 H H' (le_max_left _ _) hHH
      refine hl.trans ?_
      have hH0 : 0 < H := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hrat : H' / H ≤ 2 * (a * b) := by
        rw [div_le_iff₀ hH0]
        have hHge : U / (2 * a) ≤ H := le_max_right _ _
        calc H' = U / b := rfl
          _ ≤ 2 * a * H := by
              rw [div_le_iff₀ (by linarith)]
              have : U ≤ 2 * a * H := by rw [div_le_iff₀ (by positivity)] at hHge; linarith
              nlinarith
          _ ≤ 2 * (a * b) * H := by
              have := mul_le_mul_of_nonneg_left hb1' (show 0 ≤ 2 * (a : ℝ) * H by
                have : (0 : ℝ) ≤ a := by linarith
                exact mul_nonneg (by linarith) hH0.le)
              linarith
      have hlog : Real.log (H' / H) ≤ 1 + Real.log (a * b) := by
        have hpos : 0 < H' / H := div_pos (div_pos (by linarith) (by linarith)) hH0
        refine (Real.log_le_log hpos hrat).trans ?_
        rw [Real.log_mul (by norm_num) (by positivity)]
        have := Real.log_two_lt_d9; linarith
      have hD : 0 ≤ Cl * D a * D b := by simp only [D]; positivity
      simp only [D] at hD ⊢
      have : 1 + Real.log (H' / H) ≤ 2 * (1 + Real.log (a * b)) := by linarith
      nlinarith
    · have hG : G = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
        obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
        have h3 : (l : ℝ) ≤ H' := by
          have := (Finset.mem_Icc.mp hl1).2
          have h4 : (l : ℝ) ≤ ⌊H'⌋₊ := by exact_mod_cast this
          exact h4.trans (Nat.floor_le (by positivity))
        exact hHH (hl2.trans h3)
      rw [hG, Finset.sum_empty]
      simp only [D]; positivity
  refine (Finset.sum_le_sum hfib).trans ?_
  have e : ∀ ab ∈ T, 2 * Cl * D ab.1 * D ab.2 * (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2) =
      2 * Cl * (D ab.1 * D ab.2 * (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2)) := by
    intro ab _; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun ab => (1 : ℝ) < (ab.1 * ab.2 : ℝ)), add_comm]
  refine add_le_add ?_ ?_
  · calc ∑ ab ∈ T.filter (fun ab => ¬ (1 : ℝ) < (ab.1 * ab.2 : ℝ)),
          D ab.1 * D ab.2 * (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2)
        ≤ ∑ ab ∈ ({(1, 1)} : Finset (ℕ × ℕ)),
          D ab.1 * D ab.2 * (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ab hab _ => ?_
          · intro ab hab
            obtain ⟨hT, hlt⟩ := Finset.mem_filter.mp hab
            obtain ⟨hab1, -, -⟩ := Finset.mem_filter.mp hT
            obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab1
            have ha1 : 1 ≤ ab.1 := (Finset.mem_Icc.mp ha).1
            have hb1 : 1 ≤ ab.2 := (Finset.mem_Icc.mp hb).1
            push_neg at hlt
            have : ab.1 * ab.2 ≤ 1 := by exact_mod_cast hlt
            have h1 : ab.1 = 1 := by nlinarith
            have h2 : ab.2 = 1 := by nlinarith
            simp [Prod.ext_iff, h1, h2]
          · simp only [Finset.mem_singleton] at hab
            subst hab; simp [D]
      _ = 1 := by simp [D]
  · refine le_trans ?_ htail
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ab hab _ => ?_
    · intro ab hab
      obtain ⟨hT, hlt⟩ := Finset.mem_filter.mp hab
      obtain ⟨hab1, hcop, htame, hQ4⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hab1, hcop, htame, hlt, hQ4⟩
    · have h1 := (Finset.mem_filter.mp hab).2.2.2.1
      have hl : 0 ≤ Real.log ((ab.1 : ℝ) * ab.2) := Real.log_nonneg h1.le
      have : 0 ≤ 1 + Real.log ((ab.1 : ℝ) * ab.2) := by linarith
      positivity

end MixU

namespace MixE

lemma one_sub_exp_inv_le (t : ℝ) (ht : 0 < t) : 1 / (1 - Real.exp (-t)) ≤ 1 + 1 / t := by
  have h1 : Real.exp (-t) ≤ 1 / (1 + t) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp t])
  have h2 : t / (1 + t) ≤ 1 - Real.exp (-t) := by
    have : 1 - 1 / (1 + t) = t / (1 + t) := by field_simp; ring
    linarith
  have hpos : 0 < t / (1 + t) := by positivity
  calc 1 / (1 - Real.exp (-t)) ≤ 1 / (t / (1 + t)) := one_div_le_one_div_of_le hpos h2
    _ = 1 + 1 / t := by field_simp; ring

/-- a geometric tail -/
lemma geom_tail (t : ℝ) (ht : 0 < t) (T N : ℕ) :
    ∑ l ∈ (Finset.range N).filter (fun l => T < l), Real.exp (-t * l) ≤
      Real.exp (-t * T) * (1 + 1 / t) := by
  set r := Real.exp (-t)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he : ∀ l : ℕ, Real.exp (-t * l) = r ^ l := fun l => by
    simp only [r]; rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [he]
  have hs : (Finset.range N).filter (fun l => T < l) = Finset.Ico (T + 1) N := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hs, Finset.sum_Ico_eq_sum_range]
  have hgs : ∀ n : ℕ, ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
    intro n
    rw [geom_sum_eq hr1.ne, show r ^ n - 1 = -(1 - r ^ n) by ring,
      show r - 1 = -(1 - r) by ring, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (by linarith)
  calc ∑ k ∈ Finset.range (N - (T + 1)), r ^ (T + 1 + k)
      = r ^ (T + 1) * ∑ k ∈ Finset.range (N - (T + 1)), r ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_add]
    _ ≤ r ^ (T + 1) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (hgs _) (by positivity)
    _ ≤ r ^ T * (1 / (1 - r)) := by
        have h1r : 0 < 1 - r := by linarith
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ T)
    _ ≤ r ^ T * (1 + 1 / t) :=
        mul_le_mul_of_nonneg_left (one_sub_exp_inv_le t ht) (by positivity)

end MixE

namespace MixE

variable {M : ℕ} [NeZero M] (F : Newform M 2)

lemma coeff_div_eq (l : ℕ) (hl : 1 ≤ l) : coeffF F l / l = lam F l / Real.sqrt l := by
  unfold lam
  have hs : ((Real.sqrt l : ℝ) : ℂ) * ((Real.sqrt l : ℝ) : ℂ) = (l : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  rw [div_div, hs]

lemma norm_exp_sub_one_le (x : ℝ) (hx : 0 ≤ x) : |Real.exp (-x) - 1| ≤ x := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith)])]
  linarith [Real.add_one_le_exp (-x)]

lemma sum_biUnion_le' {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- the class part: for fixed `n`, the `l > Y₀` in the classes `l ≡ ηn (p^i)` -/
lemma class_part (p i : ℕ) [hpf : Fact p.Prime] (hi : 1 ≤ i) (n : ℕ) (Y₀ : ℝ) (hY : 1 ≤ Y₀)
    (T₀ : ℕ) (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l)
    (hfb : ∀ l : ℕ, Y₀ < l → f l ≤ (l : ℝ) ^ (-(3 / 8 : ℝ))) :
    ∑ l ∈ (Finset.Icc 1 T₀).filter (fun l : ℕ => Y₀ < l ∧
        ∃ η ∈ Delta p i, (l : ZMod (p ^ i)) = η * (n : ZMod (p ^ i))), f l ≤
      (p - 1) * (Y₀ ^ (-(3 / 8 : ℝ)) +
        ((p ^ i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ)) * ((T₀ / p ^ i : ℕ) : ℝ) ^ (1 - 3 / 8 : ℝ) /
          (1 - 3 / 8)) := by
  haveI : NeZero (p ^ i) := ⟨pow_ne_zero _ hpf.out.ne_zero⟩
  set ΔF := (Delta p i : Set (ZMod (p ^ i))ˣ).toFinset
  set cls : (ZMod (p ^ i))ˣ → Finset ℕ := fun η =>
    (Finset.Icc 1 T₀).filter (fun l : ℕ => l % p ^ i = (((η : ZMod (p ^ i)) * n).val) % p ^ i ∧
      Y₀ < l)
  have hsub : (Finset.Icc 1 T₀).filter (fun l : ℕ => Y₀ < l ∧
      ∃ η ∈ Delta p i, (l : ZMod (p ^ i)) = η * (n : ZMod (p ^ i))) ⊆ ΔF.biUnion cls := by
    intro l hl
    obtain ⟨hlI, hY', η, hη, hcong⟩ := Finset.mem_filter.mp hl
    refine Finset.mem_biUnion.mpr ⟨η, by simpa [ΔF] using hη, Finset.mem_filter.mpr ⟨hlI, ?_, hY'⟩⟩
    rw [← ZMod.val_natCast, hcong, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf _).trans ?_
  refine (sum_biUnion_le' _ _ f hf).trans ?_
  have hcard : (ΔF.card : ℝ) = p - 1 := by
    have := FourierAux.card_Delta_finset (p := p) i hi
    have h' : ((ΔF.card : ℕ) : ℂ) = ((p - 1 : ℝ) : ℂ) := by rw [this]; push_cast; ring
    exact_mod_cast h'
  calc ∑ η ∈ ΔF, ∑ l ∈ cls η, f l
      ≤ ∑ _η ∈ ΔF, (Y₀ ^ (-(3 / 8 : ℝ)) +
        ((p ^ i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ)) * ((T₀ / p ^ i : ℕ) : ℝ) ^ (1 - 3 / 8 : ℝ) /
          (1 - 3 / 8)) := by
        refine Finset.sum_le_sum fun η _ => ?_
        exact class_sum (3 / 8) (by norm_num) (by norm_num) (p ^ i)
          (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpf.out.ne_zero)) _ Y₀ hY T₀ f hf hfb
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

end MixE

namespace MixE

variable {M : ℕ} [NeZero M] (F : Newform M 2)

/-- the weight of the pair `(l, n)`: the indicator of a common class modulo `p^i` -/
noncomputable def ind (p i l n : ℕ) : ℝ :=
  if ∃ η ∈ Delta p i, (l : ZMod (p ^ i)) = η * (n : ZMod (p ^ i)) then 1 else 0

lemma ind_nonneg (p i l n : ℕ) : 0 ≤ ind p i l n := by unfold ind; split_ifs <;> norm_num

/-- the main term minus `P_U`, partial sums over `l` -/
lemma main_partial (p i : ℕ) [hpf : Fact p.Prime] (hi : 1 ≤ i) (w : ℝ → ℝ) (hw : IsCutoff w)
    (U C Y₀ : ℝ) (T₀ : ℕ) (hU : 2 ≤ U) (hC : 0 < C) (hY : U ≤ Y₀)
    (hUQ : U ^ 8 ≤ (p : ℝ) ^ i) (hYQ : Y₀ ≤ (p : ℝ) ^ i)
    (hYU : Y₀ * U ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)) (Cl : ℝ)
    (hline : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)))
    (Ct : ℝ)
    (htail : (∑ ab ∈ (Finset.Icc 1 (p ^ i) ×ˢ Finset.Icc 1 (p ^ i)).filter (fun ab =>
            Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧ (1 : ℝ) < (ab.1 * ab.2 : ℝ) ∧
              (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)),
          ((ab.1.divisors.card : ℝ) ^ 2 * (ab.2.divisors.card : ℝ) ^ 2 *
            (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2))) ≤ Ct)
    (K₁ : ℝ) (hK₁pos : 0 < K₁)
    (hK₁ : ∀ l : ℕ, 1 ≤ l → ‖lam F l‖ / Real.sqrt l ≤ K₁ * (l : ℝ) ^ (-(3 / 8 : ℝ)))
    (N : ℕ) :
    ∑ l ∈ (Finset.range N).filter (fun l => ¬ p ∣ l),
      ‖coeffF F l / l * (Real.exp (-(2 * Real.pi * l / C)) : ℂ) -
        (if l ∈ idx p U then lam F l / Real.sqrt l * (w (l / U) : ℂ) else 0)‖ *
      ∑ n ∈ idx p U, ‖lam F n / Real.sqrt n * (w (n / U) : ℂ)‖ * ind p i l n ≤
      Real.pi * U / C * (Cl * (1 + Real.log U) * (1 + Ct)) + 2 * (2 * Cl * (1 + Ct)) +
        (∑ n ∈ idx p U, ‖lam F n / Real.sqrt n * (w (n / U) : ℂ)‖) *
          ((p - 1) * K₁ * (Y₀ ^ (-(3 / 8 : ℝ)) + ((p ^ i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ)) *
            ((T₀ / p ^ i : ℕ) : ℝ) ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8)) +
          K₁ * Real.exp (-(2 * Real.pi / C) * T₀) * (1 + 1 / (2 * Real.pi / C))) := by
  have hpp := hpf.out
  have hU0 : 0 < U := by linarith
  set β : ℕ → ℂ := fun l => coeffF F l / l * (Real.exp (-(2 * Real.pi * l / C)) : ℂ)
  set c : ℕ → ℂ := fun n => lam F n / Real.sqrt n * (w (n / U) : ℂ)
  set c' : ℕ → ℂ := fun l => if l ∈ idx p U then c l else 0
  set Sc := ∑ n ∈ idx p U, ‖c n‖
  set g : ℕ → ℝ := fun l => ‖β l - c' l‖ * ∑ n ∈ idx p U, ‖c n‖ * ind p i l n
  show ∑ l ∈ (Finset.range N).filter (fun l => ¬ p ∣ l), g l ≤ _
  have hg0 : ∀ l, 0 ≤ g l := fun l => mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (ind_nonneg _ _ _ _))
  have hidx : ∀ n ∈ idx p U, 1 ≤ n ∧ (n : ℝ) ≤ U ∧ ¬ p ∣ n := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp h1
    exact ⟨h3, (Nat.cast_le.mpr h4).trans (Nat.floor_le hU0.le), h2⟩
  have hw1 : ∀ x : ℝ, 0 ≤ x → |w x| ≤ 1 := fun x hx => by
    have := hw.2.1 x hx; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hc_le : ∀ n : ℕ, ‖c n‖ ≤ ‖lam F n‖ / Real.sqrt n := by
    intro n
    simp only [c]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) (hw1 _ (by positivity))
  have hβ : ∀ l : ℕ, 1 ≤ l → ‖β l‖ ≤ ‖lam F l‖ / Real.sqrt l * Real.exp (-(2 * Real.pi * l / C)) := by
    intro l hl
    simp only [β]
    rw [coeff_div_eq F l hl, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hexp1 : ∀ l : ℕ, Real.exp (-(2 * Real.pi * l / C)) ≤ 1 := by
    intro l
    have : 0 ≤ 2 * Real.pi * l / C := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  set L := (Finset.range N).filter (fun l => ¬ p ∣ l)
  have hL1 : ∀ l ∈ L, 1 ≤ l ∧ ¬ p ∣ l := by
    intro l hl
    obtain ⟨-, h⟩ := Finset.mem_filter.mp hl
    refine ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => h (h0 ▸ dvd_zero p), h⟩
  rw [← Finset.sum_filter_add_sum_filter_not L (fun l : ℕ => (l : ℝ) ≤ U / 2)]
  rw [← Finset.sum_filter_add_sum_filter_not (L.filter (fun l : ℕ => ¬ (l : ℝ) ≤ U / 2))
    (fun l : ℕ => (l : ℝ) ≤ Y₀)]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((L.filter (fun l : ℕ => ¬ (l : ℝ) ≤ U / 2)).filter (fun l : ℕ => ¬ (l : ℝ) ≤ Y₀))
    (fun l : ℕ => l ≤ T₀)]
  -- the pair sums
  set PS : Finset ℕ → Finset ℕ → ℝ := fun S₁ S₂ => ∑ l ∈ S₁, ∑ n ∈ S₂,
    ‖lam F l‖ / Real.sqrt l * (‖lam F n‖ / Real.sqrt n) *
      (if ∃ η ∈ Delta p i, (l : ZMod (p ^ i)) = η * (n : ZMod (p ^ i)) then 1 else 0)
  have hgPS : ∀ (S₁ : Finset ℕ) (K : ℝ), 0 ≤ K → (∀ l ∈ S₁, 1 ≤ l → ‖β l - c' l‖ ≤ K * (‖lam F l‖ / Real.sqrt l)) →
      (∀ l ∈ S₁, 1 ≤ l) → ∑ l ∈ S₁, g l ≤ K * PS S₁ (idx p U) := by
    intro S₁ K hK hb h1
    simp only [PS, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    simp only [g]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have h := hb l hl (h1 l hl)
    have hc := hc_le n
    have hi0 := ind_nonneg p i l n
    have : ind p i l n = (if ∃ η ∈ Delta p i, (l : ZMod (p ^ i)) = η * (n : ZMod (p ^ i)) then 1 else 0) := by unfold ind; split_ifs <;> rfl
    rw [← this]
    calc ‖β l - c' l‖ * (‖c n‖ * ind p i l n) ≤ (K * (‖lam F l‖ / Real.sqrt l)) *
          ((‖lam F n‖ / Real.sqrt n) * ind p i l n) :=
          mul_le_mul h (mul_le_mul_of_nonneg_right hc hi0) (by positivity) (by positivity)
      _ = _ := by ring
  have hPSmono : ∀ S₁ S₁' S₂ : Finset ℕ, S₁ ⊆ S₁' → PS S₁ S₂ ≤ PS S₁' S₂ := by
    intro S₁ S₁' S₂ h
    refine Finset.sum_le_sum_of_subset_of_nonneg h fun l _ _ => Finset.sum_nonneg fun n _ => ?_
    split_ifs <;> positivity
  -- P1
  have hP1 : ∑ l ∈ L.filter (fun l : ℕ => (l : ℝ) ≤ U / 2), g l ≤
      Real.pi * U / C * (Cl * (1 + Real.log U) * (1 + Ct)) := by
    have hsub : L.filter (fun l : ℕ => (l : ℝ) ≤ U / 2) ⊆ idx p U := by
      intro l hl
      obtain ⟨hlL, hlU⟩ := Finset.mem_filter.mp hl
      obtain ⟨h1, h2⟩ := hL1 l hlL
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, Nat.le_floor (by linarith)⟩, h2⟩
    have hb : ∀ l ∈ L.filter (fun l : ℕ => (l : ℝ) ≤ U / 2), 1 ≤ l →
        ‖β l - c' l‖ ≤ Real.pi * U / C * (‖lam F l‖ / Real.sqrt l) := by
      intro l hl hl1
      have hlU := (Finset.mem_filter.mp hl).2
      have hli := hsub hl
      have hw1' : w (l / U) = 1 := hw.2.2.1 _ (by positivity) (by rw [div_le_iff₀ hU0]; linarith)
      simp only [β, c', c, if_pos hli, hw1', Complex.ofReal_one, mul_one]
      rw [coeff_div_eq F l hl1, ← mul_sub_one, norm_mul, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hx : 0 ≤ 2 * Real.pi * l / C := by positivity
      have h1 : ‖((Real.exp (-(2 * Real.pi * l / C)) : ℝ) : ℂ) - 1‖ ≤ 2 * Real.pi * l / C := by
        have := norm_exp_sub_one_le (2 * Real.pi * l / C) hx
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact this
      have h2 : 2 * Real.pi * l / C ≤ Real.pi * U / C := by
        rw [div_le_div_iff_of_pos_right hC]; nlinarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    refine (hgPS _ _ (by positivity) hb (fun l hl => (hL1 l (Finset.mem_filter.mp hl).1).1)).trans ?_
    refine mul_le_mul_of_nonneg_left ((hPSmono _ _ _ hsub).trans ?_) (by positivity)
    have := MixU.pair_bound F p i (idx p U) 1 U le_rfl (by linarith)
      (fun n hn => ⟨by exact_mod_cast (hidx n hn).1, (hidx n hn).2.1, (hidx n hn).2.2⟩) hUQ Cl hline
      Ct htail
    rw [div_one] at this
    exact this
  -- P2
  set S₂ := (L.filter (fun l : ℕ => ¬ (l : ℝ) ≤ U / 2)).filter (fun l : ℕ => (l : ℝ) ≤ Y₀)
  have hP2 : ∑ l ∈ S₂, g l ≤ 2 * (2 * Cl * (1 + Ct)) := by
    have hb : ∀ l ∈ S₂, 1 ≤ l → ‖β l - c' l‖ ≤ 2 * (‖lam F l‖ / Real.sqrt l) := by
      intro l _ hl1
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖β l‖ ≤ ‖lam F l‖ / Real.sqrt l :=
        (hβ l hl1).trans (mul_le_of_le_one_right (by positivity) (hexp1 l))
      have h2 : ‖c' l‖ ≤ ‖lam F l‖ / Real.sqrt l := by
        simp only [c']; split_ifs
        · exact hc_le l
        · simp; positivity
      linarith
    have hS₂ : ∀ l ∈ S₂, U / 2 < l ∧ (l : ℝ) ≤ Y₀ ∧ ¬ p ∣ l := by
      intro l hl
      obtain ⟨hl', hlY⟩ := Finset.mem_filter.mp hl
      obtain ⟨hlL, hlU⟩ := Finset.mem_filter.mp hl'
      exact ⟨by push_neg at hlU; exact hlU, hlY, (hL1 l hlL).2⟩
    refine (hgPS _ _ (by norm_num) hb (fun l hl => (hL1 l (Finset.mem_filter.mp
      (Finset.mem_filter.mp hl).1).1).1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact MixU.pair_bound2 F p i S₂ (idx p U) U Y₀ hU hS₂
      (fun n hn => ⟨by exact_mod_cast (hidx n hn).1, (hidx n hn).2.1, (hidx n hn).2.2⟩)
      hYQ (hY.trans hYQ) hYU Cl hline Ct htail
  -- the large `l`
  set S₃₄ := (L.filter (fun l : ℕ => ¬ (l : ℝ) ≤ U / 2)).filter (fun l : ℕ => ¬ (l : ℝ) ≤ Y₀)
  have hS₃₄ : ∀ l ∈ S₃₄, 1 ≤ l ∧ Y₀ < l ∧ c' l = 0 ∧ l < N := by
    intro l hl
    obtain ⟨hl', hlY⟩ := Finset.mem_filter.mp hl
    obtain ⟨hlL, -⟩ := Finset.mem_filter.mp hl'
    push_neg at hlY
    refine ⟨(hL1 l hlL).1, hlY, ?_, Finset.mem_range.mp (Finset.mem_filter.mp hlL).1⟩
    simp only [c']
    rw [if_neg]
    intro hli
    have := (hidx l hli).2.1
    linarith
  have hβK : ∀ l : ℕ, 1 ≤ l → ‖β l‖ ≤ K₁ * (l : ℝ) ^ (-(3 / 8 : ℝ)) * Real.exp (-(2 * Real.pi * l / C)) := by
    intro l hl
    refine (hβ l hl).trans (mul_le_mul_of_nonneg_right (hK₁ l hl) (Real.exp_pos _).le)
  have hgS : ∀ l ∈ S₃₄, g l = ‖β l‖ * ∑ n ∈ idx p U, ‖c n‖ * ind p i l n := by
    intro l hl; simp only [g, (hS₃₄ l hl).2.2.1, sub_zero]
  -- P3
  have hP3 : ∑ l ∈ S₃₄.filter (fun l => l ≤ T₀), g l ≤
      Sc * ((p - 1) * K₁ * (Y₀ ^ (-(3 / 8 : ℝ)) + ((p ^ i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ)) *
        ((T₀ / p ^ i : ℕ) : ℝ) ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8))) := by
    rw [Finset.sum_congr rfl fun l hl => hgS l (Finset.mem_filter.mp hl).1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Sc, Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    have e : ∀ l, ‖β l‖ * (‖c n‖ * ind p i l n) = ‖c n‖ * (‖β l‖ * ind p i l n) := fun l => by ring
    simp_rw [e, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hsub : ∑ l ∈ S₃₄.filter (fun l => l ≤ T₀), ‖β l‖ * ind p i l n ≤
        ∑ l ∈ (Finset.Icc 1 T₀).filter (fun l : ℕ => Y₀ < l ∧
          ∃ η ∈ Delta p i, (l : ZMod (p ^ i)) = η * (n : ZMod (p ^ i))), ‖β l‖ / K₁ * K₁ := by
      rw [← Finset.sum_filter_add_sum_filter_not (S₃₄.filter (fun l => l ≤ T₀))
        (fun l : ℕ => ∃ η ∈ Delta p i, (l : ZMod (p ^ i)) = η * (n : ZMod (p ^ i)))]
      have h0 : ∑ l ∈ (S₃₄.filter (fun l => l ≤ T₀)).filter (fun l : ℕ =>
          ¬ ∃ η ∈ Delta p i, (l : ZMod (p ^ i)) = η * (n : ZMod (p ^ i))), ‖β l‖ * ind p i l n = 0 :=
        Finset.sum_eq_zero fun l hl => by
          have := (Finset.mem_filter.mp hl).2
          simp only [ind]; rw [if_neg this, mul_zero]
      rw [h0, add_zero]
      refine (Finset.sum_le_sum fun l hl => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun _ _ _ => by positivity)
      · have := (Finset.mem_filter.mp hl).2
        simp only [ind]; rw [if_pos this, mul_one, div_mul_cancel₀ _ hK₁pos.ne']
      · intro l hl
        obtain ⟨hl1, hcond⟩ := Finset.mem_filter.mp hl
        obtain ⟨hl2, hlT⟩ := Finset.mem_filter.mp hl1
        obtain ⟨h1, hY', -, -⟩ := hS₃₄ l hl2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hlT⟩, hY', hcond⟩
    refine hsub.trans ?_
    rw [← Finset.sum_mul]
    have hcp := class_part p i hi n Y₀ (by linarith) T₀ (fun l => ‖β l‖ / K₁)
      (fun l => by positivity) (fun l hl => by
        have hl1 : 1 ≤ l := by
          have : (1 : ℝ) < l := by linarith
          exact_mod_cast this.le
        rw [div_le_iff₀ hK₁pos]
        refine (hβK l hl1).trans ?_
        have := hexp1 l
        have h0 : 0 ≤ K₁ * (l : ℝ) ^ (-(3 / 8 : ℝ)) := by positivity
        nlinarith)
    calc (∑ l ∈ (Finset.Icc 1 T₀).filter (fun l : ℕ => Y₀ < l ∧
          ∃ η ∈ Delta p i, (l : ZMod (p ^ i)) = η * (n : ZMod (p ^ i))), ‖β l‖ / K₁) * K₁
        ≤ ((p - 1) * (Y₀ ^ (-(3 / 8 : ℝ)) +
          ((p ^ i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ)) * ((T₀ / p ^ i : ℕ) : ℝ) ^ (1 - 3 / 8 : ℝ) /
            (1 - 3 / 8))) * K₁ := mul_le_mul_of_nonneg_right hcp hK₁pos.le
      _ = _ := by ring
  -- P4
  have hP4 : ∑ l ∈ S₃₄.filter (fun l => ¬ l ≤ T₀), g l ≤
      Sc * (K₁ * Real.exp (-(2 * Real.pi / C) * T₀) * (1 + 1 / (2 * Real.pi / C))) := by
    have hb : ∀ l ∈ S₃₄.filter (fun l => ¬ l ≤ T₀), g l ≤ Sc * (K₁ * Real.exp (-(2 * Real.pi / C) * l)) := by
      intro l hl
      have hl3 := (Finset.mem_filter.mp hl).1
      rw [hgS l hl3]
      obtain ⟨h1, -, -, -⟩ := hS₃₄ l hl3
      have hsum : ∑ n ∈ idx p U, ‖c n‖ * ind p i l n ≤ Sc :=
        Finset.sum_le_sum fun n _ => mul_le_of_le_one_right (norm_nonneg _) (by
          unfold ind; split_ifs <;> norm_num)
      have hβ' : ‖β l‖ ≤ K₁ * Real.exp (-(2 * Real.pi / C) * l) := by
        refine (hβK l h1).trans ?_
        have hr : (l : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h1) (by norm_num)
        rw [show -(2 * Real.pi / C) * l = -(2 * Real.pi * l / C) by ring]
        have he := Real.exp_pos (-(2 * Real.pi * l / C))
        calc K₁ * (l : ℝ) ^ (-(3 / 8 : ℝ)) * Real.exp (-(2 * Real.pi * l / C))
            = (K₁ * Real.exp (-(2 * Real.pi * l / C))) * (l : ℝ) ^ (-(3 / 8 : ℝ)) := by ring
          _ ≤ (K₁ * Real.exp (-(2 * Real.pi * l / C))) * 1 :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = _ := by ring
      have hSc : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => norm_nonneg _
      calc ‖β l‖ * ∑ n ∈ idx p U, ‖c n‖ * ind p i l n ≤ (K₁ * Real.exp (-(2 * Real.pi / C) * l)) * Sc :=
            mul_le_mul hβ' hsum (Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _)
              (ind_nonneg _ _ _ _)) (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hSc : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [mul_assoc K₁]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK₁pos.le) hSc
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (Real.exp_pos _).le)
      (geom_tail (2 * Real.pi / C) (by positivity) T₀ N)
    intro l hl
    obtain ⟨hl3, hlT⟩ := Finset.mem_filter.mp hl
    obtain ⟨-, -, -, hlN⟩ := hS₃₄ l hl3
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlN, by omega⟩
  have hSc : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

end MixE


namespace MixF

variable (p : ℕ) [hpf : Fact p.Prime] (j : ℕ)

lemma conj_char (χ : DirichletCharacter ℂ (p ^ j)) (m : ℕ) (hm : ¬ p ∣ m) :
    conj (χ (m : ZMod (p ^ j))) = χ ((MixU.uN p j m)⁻¹ : (ZMod (p ^ j))ˣ) := by
  rw [MixU.char_uN p j χ m hm]
  have h1 : χ (MixU.uN p j m : ZMod (p ^ j)) * χ ((MixU.uN p j m)⁻¹ : (ZMod (p ^ j))ˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h2 : ‖χ (MixU.uN p j m : ZMod (p ^ j))‖ = 1 := χ.unit_norm_eq_one _
  have h3 : χ (MixU.uN p j m : ZMod (p ^ j)) * conj (χ (MixU.uN p j m : ZMod (p ^ j))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; simp
  have hne : χ (MixU.uN p j m : ZMod (p ^ j)) ≠ 0 := by
    intro h; rw [h] at h2; simp at h2
  exact mul_left_cancel₀ hne (h3.trans h1.symm)

/-- the character sum of a pair -/
lemma pair_char_bound (hp : p ≠ 2) (hj : 2 ≤ j) (l n : ℕ) (hl : ¬ p ∣ l) (hn : ¬ p ∣ n) :
    ‖∑ χ ∈ Xchars p j, χ (l : ZMod (p ^ j)) * conj (χ (n : ZMod (p ^ j)))‖ ≤
      (p : ℝ) ^ (j - 1) * MixE.ind p j l n + (p : ℝ) ^ (j - 2) * MixE.ind p (j - 1) l n := by
  have e : ∀ χ ∈ Xchars p j, χ (l : ZMod (p ^ j)) * conj (χ (n : ZMod (p ^ j))) =
      χ ((MixU.uN p j l * (MixU.uN p j n)⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) := by
    intro χ _
    rw [conj_char p j χ n hn, MixU.char_uN p j χ l hl, Units.val_mul, map_mul]
  rw [Finset.sum_congr rfl e, FourierAux.sum_Xchars hp j hj]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs with h
    · have := MixU.cond_Delta p j l n hl hn h
      simp only [MixE.ind, if_pos this, mul_one, norm_pow, Complex.norm_natCast]; rfl
    · simp only [norm_zero]
      exact mul_nonneg (by positivity) (MixE.ind_nonneg _ _ _ _)
  · split_ifs with h
    · have := MixU.cond_Hj p j l n hl hn h
      simp only [MixE.ind, if_pos this, mul_one, norm_pow, Complex.norm_natCast]; rfl
    · simp only [norm_zero]
      exact mul_nonneg (by positivity) (MixE.ind_nonneg _ _ _ _)

end MixF

namespace MixF

variable {M : ℕ} [NeZero M] (F : Newform M 2)

/-- **term A**: the main term of `afe` against `P_U`, minus the mean square -/
lemma termA (p j : ℕ) [hpf : Fact p.Prime] (hp : p ≠ 2) (hj : 2 ≤ j) (w : ℝ → ℝ) (hw : IsCutoff w)
    (U C K₁ Bj Bj1 : ℝ) (hU : 2 ≤ U) (hC : 0 < C) (hK₁pos : 0 < K₁)
    (hK₁ : ∀ l : ℕ, 1 ≤ l → ‖lam F l‖ / Real.sqrt l ≤ K₁ * (l : ℝ) ^ (-(3 / 8 : ℝ)))
    (hB : ∀ i ∈ ({j, j - 1} : Finset ℕ), ∀ N : ℕ,
      ∑ l ∈ (Finset.range N).filter (fun l => ¬ p ∣ l),
        ‖coeffF F l / l * (Real.exp (-(2 * Real.pi * l / C)) : ℂ) -
          (if l ∈ idx p U then lam F l / Real.sqrt l * (w (l / U) : ℂ) else 0)‖ *
        ∑ n ∈ idx p U, ‖lam F n / Real.sqrt n * (w (n / U) : ℂ)‖ * MixE.ind p i l n ≤
        if i = j then Bj else Bj1) :
    ‖(∑ χ ∈ Xchars p j, Asum F χ C * conj (PU F w p χ U)) / (Xchars p j).card -
        ((∑ χ ∈ Xchars p j, ‖PU F w p χ U‖ ^ 2) / (Xchars p j).card : ℝ)‖ ≤
      p / (p - 1) * Bj + 1 / (p - 1) * Bj1 := by
  have hpp := hpf.out
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  have hU0 : 0 < U := by linarith
  set β : ℕ → ℂ := fun l => coeffF F l / l * (Real.exp (-(2 * Real.pi * l / C)) : ℂ)
  set c : ℕ → ℂ := fun n => lam F n / Real.sqrt n * (w (n / U) : ℂ)
  set c' : ℕ → ℂ := fun l => if l ∈ idx p U then c l else 0
  set d : ℕ → ℂ := fun l => β l - c' l
  set X := Xchars p j
  -- the two expansions
  have hA : ∀ χ : DirichletCharacter ℂ (p ^ j), Asum F χ C = ∑' l, β l * χ l := by
    intro χ
    unfold Asum
    congr 1; funext l
    simp only [β]
    rw [show -2 * Real.pi * l / C = -(2 * Real.pi * l / C) by ring]
    ring
  have hP : ∀ χ : DirichletCharacter ℂ (p ^ j), PU F w p χ U = ∑' l, c' l * χ l := by
    intro χ
    rw [tsum_eq_sum (s := idx p U) (fun l hl => by simp only [c', if_neg hl, zero_mul])]
    unfold PU
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [c', if_pos hl, c]
  -- summability
  set r := Real.exp (-(2 * Real.pi / C))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have : 0 < 2 * Real.pi / C := by have := Real.pi_pos; positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hβb : ∀ l, ‖β l‖ ≤ K₁ * r ^ l := by
    intro l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [β]; positivity
    simp only [β]
    rw [MixE.coeff_div_eq F l hl, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h1 := hK₁ l hl
    have h2 : (l : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hl) (by norm_num)
    have h3 : Real.exp (-(2 * Real.pi * l / C)) = r ^ l := by
      simp only [r]; rw [← Real.exp_nat_mul]; ring_nf
    rw [h3]
    have : ‖lam F l‖ / Real.sqrt l ≤ K₁ := h1.trans (by nlinarith)
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hr0 l)
  have hsβ : Summable (fun l => ‖β l‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hβb
      ((summable_geometric_of_lt_one hr0 hr1).mul_left K₁)
  have hsc' : Summable (fun l => ‖c' l‖) :=
    summable_of_ne_finset_zero (s := idx p U) (fun l hl => by simp only [c', if_neg hl, norm_zero])
  have hsd : Summable (fun l => ‖d l‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => norm_sub_le _ _) (hsβ.add hsc')
  have hχ1 : ∀ (χ : DirichletCharacter ℂ (p ^ j)) (l : ℕ), ‖χ (l : ZMod (p ^ j))‖ ≤ 1 :=
    fun χ l => DirichletCharacter.norm_le_one χ _
  -- the difference as a single series
  set G : ℕ → ℂ := fun l => ∑ χ ∈ X, χ (l : ZMod (p ^ j)) * conj (PU F w p χ U)
  have hdiff : ∑ χ ∈ X, Asum F χ C * conj (PU F w p χ U) -
      ∑ χ ∈ X, ((‖PU F w p χ U‖ ^ 2 : ℝ) : ℂ) = ∑' l, d l * G l := by
    have hsq : ∀ χ : DirichletCharacter ℂ (p ^ j),
        ((‖PU F w p χ U‖ ^ 2 : ℝ) : ℂ) = PU F w p χ U * conj (PU F w p χ U) := fun χ => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hsq]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ χ ∈ X, Asum F χ C * conj (PU F w p χ U) - PU F w p χ U * conj (PU F w p χ U) =
        ∑' l, d l * (χ (l : ZMod (p ^ j)) * conj (PU F w p χ U)) := by
      intro χ _
      rw [← sub_mul, hA χ]
      conv_lhs => rw [hP χ]
      have hs1 : Summable (fun l => β l * χ (l : ZMod (p ^ j))) :=
        Summable.of_norm_bounded hsβ (fun l => by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hχ1 χ l))
      have hs2 : Summable (fun l => c' l * χ (l : ZMod (p ^ j))) :=
        Summable.of_norm_bounded hsc' (fun l => by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hχ1 χ l))
      rw [← hs1.tsum_sub hs2, ← tsum_mul_right]
      refine tsum_congr fun l => ?_
      simp only [d]; rw [← hP χ]; ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Summable.tsum_finsetSum]
    · refine tsum_congr fun l => ?_
      simp only [G, Finset.mul_sum]
    · intro χ _
      refine Summable.of_norm_bounded (hsd.mul_right (∑ n ∈ idx p U, ‖c n‖)) (fun l => ?_)
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχ1 χ l)).trans ?_
      rw [Complex.norm_conj]
      unfold PU
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hχ1 χ n)
  -- the bound for `G`
  have hG0 : ∀ l, p ∣ l → G l = 0 := by
    intro l hl
    refine Finset.sum_eq_zero fun χ _ => ?_
    have : ¬ IsUnit (l : ZMod (p ^ j)) := by
      rw [ZMod.isUnit_iff_coprime]
      intro hc
      have := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) hc
      exact (Nat.Prime.coprime_iff_not_dvd hpp).mp this.symm hl
    rw [MulChar.map_nonunit χ this, zero_mul]
  have hGb : ∀ l, ¬ p ∣ l → ‖G l‖ ≤ ∑ n ∈ idx p U, ‖c n‖ *
      ((p : ℝ) ^ (j - 1) * MixE.ind p j l n + (p : ℝ) ^ (j - 2) * MixE.ind p (j - 1) l n) := by
    intro l hl
    have e : G l = ∑ n ∈ idx p U, conj (c n) *
        ∑ χ ∈ X, χ (l : ZMod (p ^ j)) * conj (χ (n : ZMod (p ^ j))) := by
      simp only [G, PU, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun χ _ => ?_
      simp only [c, map_mul]; ring
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact pair_char_bound p j hp hj l n hl (Finset.mem_filter.mp hn).2
  set Gmax := ∑ χ ∈ X, ∑ n ∈ idx p U, ‖c n‖
  have hGmax : ∀ l, ‖G l‖ ≤ Gmax := by
    intro l
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
    rw [norm_mul, Complex.norm_conj]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχ1 χ l)).trans ?_
    unfold PU
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hχ1 χ n)
  have hsum : Summable (fun l => ‖d l * G l‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hGmax l) (norm_nonneg _))
      (hsd.mul_right Gmax)
  have htot : ‖∑' l, d l * G l‖ ≤ (p : ℝ) ^ (j - 1) * Bj + (p : ℝ) ^ (j - 2) * Bj1 := by
    refine (norm_tsum_le_tsum_norm hsum).trans ?_
    refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun N => ?_
    have hBj := hB j (by simp) N
    have hBj1 := hB (j - 1) (by simp) N
    rw [if_pos rfl] at hBj
    rw [if_neg (by omega)] at hBj1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun l => p ∣ l)]
    rw [Finset.sum_eq_zero fun l hl => by rw [hG0 l (Finset.mem_filter.mp hl).2, mul_zero, norm_zero],
      zero_add]
    calc ∑ l ∈ (Finset.range N).filter (fun l => ¬ p ∣ l), ‖d l * G l‖
        ≤ ∑ l ∈ (Finset.range N).filter (fun l => ¬ p ∣ l), ‖d l‖ * ∑ n ∈ idx p U, ‖c n‖ *
          ((p : ℝ) ^ (j - 1) * MixE.ind p j l n + (p : ℝ) ^ (j - 2) * MixE.ind p (j - 1) l n) := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hGb l (Finset.mem_filter.mp hl).2) (norm_nonneg _)
      _ = (p : ℝ) ^ (j - 1) * ∑ l ∈ (Finset.range N).filter (fun l => ¬ p ∣ l), ‖d l‖ *
            ∑ n ∈ idx p U, ‖c n‖ * MixE.ind p j l n +
          (p : ℝ) ^ (j - 2) * ∑ l ∈ (Finset.range N).filter (fun l => ¬ p ∣ l), ‖d l‖ *
            ∑ n ∈ idx p U, ‖c n‖ * MixE.ind p (j - 1) l n := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ => by ring
      _ ≤ _ := by
          have h1 : (0 : ℝ) ≤ (p : ℝ) ^ (j - 1) := by positivity
          have h2 : (0 : ℝ) ≤ (p : ℝ) ^ (j - 2) := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_left hBj h1) (mul_le_mul_of_nonneg_left hBj1 h2)
  -- divide by `|𝒳|`
  have hcard : ((X.card : ℕ) : ℝ) = (p : ℝ) ^ (j - 2) * (p - 1) := by
    rw [(Xchars_facts p hp j hj).1]; push_cast [Nat.cast_sub hpp.one_le]; ring
  have hX0 : (0 : ℝ) < (p : ℝ) ^ (j - 2) * (p - 1) := by
    have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  have e2 : (∑ χ ∈ X, Asum F χ C * conj (PU F w p χ U)) / X.card -
      (((∑ χ ∈ X, ‖PU F w p χ U‖ ^ 2) / X.card : ℝ) : ℂ) = (∑' l, d l * G l) / X.card := by
    rw [← hdiff]; push_cast; ring
  rw [e2, norm_div, Complex.norm_natCast, hcard, div_le_iff₀ hX0]
  refine htot.trans (le_of_eq ?_)
  have hpow : (p : ℝ) ^ (j - 1) = p * (p : ℝ) ^ (j - 2) := by rw [← pow_succ']; congr 1; omega
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    linarith
  rw [hpow]; field_simp

end MixF

namespace MixF

variable {M : ℕ} [NeZero M] (F : Newform M 2)

/-- `Σ_{l ≥ 1} l^{-3/8} e^{-2πl/X}`, partial sums -/
lemma dual_series (X : ℝ) (hX : 0 < X) (T₁ N : ℕ) (f : ℕ → ℝ) (hf0 : ∀ l, 0 ≤ f l)
    (hf : ∀ l, f l ≤ (if l = 0 then 0 else (l : ℝ) ^ (-(3 / 8 : ℝ)) * Real.exp (-(2 * Real.pi / X) * l))) :
    ∑ l ∈ Finset.range N, f l ≤
      (T₁ : ℝ) ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8) + Real.exp (-(2 * Real.pi / X) * T₁) *
        (1 + 1 / (2 * Real.pi / X)) := by
  have hpi := Real.pi_pos
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun l => l ≤ T₁)]
  refine add_le_add ?_ ?_
  · calc ∑ l ∈ (Finset.range N).filter (fun l => l ≤ T₁), f l
        ≤ ∑ l ∈ Finset.Icc 1 T₁, (l : ℝ) ^ (-(3 / 8 : ℝ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range N).filter (fun l => l ≤ T₁))
            (fun l => l = 0)]
          rw [Finset.sum_eq_zero fun l hl => by
            have h0 := (Finset.mem_filter.mp hl).2
            have := hf l; rw [if_pos h0] at this; linarith [hf0 l], zero_add]
          refine (Finset.sum_le_sum fun l hl => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun _ _ _ => by positivity)
          · have h0 := (Finset.mem_filter.mp hl).2
            refine (hf l).trans ?_
            rw [if_neg h0]
            exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
              have : 0 ≤ 2 * Real.pi / X * l := by positivity
              linarith))
          · intro l hl
            obtain ⟨hl1, h0⟩ := Finset.mem_filter.mp hl
            obtain ⟨-, hlT⟩ := Finset.mem_filter.mp hl1
            exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, hlT⟩
      _ ≤ _ := MixE.sum_rpow_neg_le (3 / 8) (by norm_num) (by norm_num) T₁
  · calc ∑ l ∈ (Finset.range N).filter (fun l => ¬ l ≤ T₁), f l
        ≤ ∑ l ∈ (Finset.range N).filter (fun l => T₁ < l), Real.exp (-(2 * Real.pi / X) * l) := by
          rw [show (Finset.range N).filter (fun l => ¬ l ≤ T₁) =
            (Finset.range N).filter (fun l => T₁ < l) by
              ext l; simp only [Finset.mem_filter, not_le]]
          refine Finset.sum_le_sum fun l hl => ?_
          have hl1 : 1 ≤ l := by have := (Finset.mem_filter.mp hl).2; omega
          refine (hf l).trans ?_
          rw [if_neg (by omega)]
          exact mul_le_of_le_one_left (Real.exp_pos _).le
            (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hl1) (by norm_num))
      _ ≤ _ := MixE.geom_tail (2 * Real.pi / X) (by positivity) T₁ N

end MixF

namespace MixF

variable {M : ℕ} [NeZero M] (F : Newform M 2)

/-- the character sum in the dual term -/
lemma dual_char (p j : ℕ) [hpf : Fact p.Prime] (hp : p ≠ 2) (hj : 2 ≤ j) (hpM : ¬ p ∣ M) (l n : ℕ) :
    ‖∑ χ ∈ Xchars p j, χ (M : ZMod (p ^ j)) * tau χ ^ 2 * (χ⁻¹ (l : ZMod (p ^ j)) *
      conj (χ (n : ZMod (p ^ j))))‖ ≤
      2 * (p - 1) * (p : ℝ) ^ (j - 1) * (p : ℝ) ^ (j - j / 2) := by
  have hpp := hpf.out
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  have hnu : ∀ k : ℕ, p ∣ k → ¬ IsUnit (k : ZMod (p ^ j)) := by
    intro k hk hu
    rw [ZMod.isUnit_iff_coprime] at hu
    have := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) hu
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mp this.symm hk
  have hpos : (0 : ℝ) ≤ 2 * (p - 1) * (p : ℝ) ^ (j - 1) * (p : ℝ) ^ (j - j / 2) := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have : (0 : ℝ) ≤ p - 1 := by linarith
    positivity
  by_cases hl : p ∣ l
  · rw [Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit _ (hnu l hl), zero_mul, mul_zero]]
    simpa using hpos
  by_cases hn : p ∣ n
  · rw [Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit _ (hnu n hn), map_zero, mul_zero,
      mul_zero]]
    simpa using hpos
  set v := MixU.uN p j M * (MixU.uN p j l)⁻¹ * (MixU.uN p j n)⁻¹
  have e : ∀ χ ∈ Xchars p j, χ (M : ZMod (p ^ j)) * tau χ ^ 2 * (χ⁻¹ (l : ZMod (p ^ j)) *
      conj (χ (n : ZMod (p ^ j)))) = χ (v : ZMod (p ^ j)) * tau χ ^ 2 := by
    intro χ _
    rw [← MulChar.star_apply', RCLike.star_def, conj_char p j χ l hl, conj_char p j χ n hn,
      MixU.char_uN p j χ M hpM]
    simp only [v, Units.val_mul, map_mul]; ring
  rw [Finset.sum_congr rfl e]
  exact MixM.gauss_avg p hp j hj v

end MixF

namespace MixF

variable {M : ℕ} [NeZero M] (F : Newform M 2)

/-- **term B**: the dual term of `afe` against `P_U` -/
lemma termB (p j : ℕ) [hpf : Fact p.Prime] (hp : p ≠ 2) (hj : 2 ≤ j) (hpM : ¬ p ∣ M)
    (w : ℝ → ℝ) (U X K₁ : ℝ) (T₁ : ℕ) (hX : 0 < X) (hK₁pos : 0 < K₁)
    (hK₁ : ∀ l : ℕ, 1 ≤ l → ‖lam F l‖ / Real.sqrt l ≤ K₁ * (l : ℝ) ^ (-(3 / 8 : ℝ)))
    (ε : ℂ) (hε : ‖ε‖ = 1) :
    ‖(∑ χ ∈ Xchars p j, ε * χ (M : ZMod (p ^ j)) * tau χ ^ 2 / ((p ^ j : ℕ) : ℂ) *
        Asum F χ⁻¹ X * conj (PU F w p χ U)) / (Xchars p j).card‖ ≤
      2 * p / (p : ℝ) ^ (j / 2) * (∑ n ∈ idx p U, ‖lam F n / Real.sqrt n * (w (n / U) : ℂ)‖) *
        (K₁ * ((T₁ : ℝ) ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8) + Real.exp (-(2 * Real.pi / X) * T₁) *
          (1 + 1 / (2 * Real.pi / X)))) := by
  have hpp := hpf.out
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  set β : ℕ → ℂ := fun l => coeffF F l / l * (Real.exp (-(2 * Real.pi * l / X)) : ℂ)
  set c : ℕ → ℂ := fun n => lam F n / Real.sqrt n * (w (n / U) : ℂ)
  set Xs := Xchars p j
  set Sc := ∑ n ∈ idx p U, ‖c n‖
  set Gb : ℝ := 2 * (p - 1) * (p : ℝ) ^ (j - 1) * (p : ℝ) ^ (j - j / 2)
  have hA : ∀ χ : DirichletCharacter ℂ (p ^ j), Asum F χ X = ∑' l, β l * χ l := by
    intro χ
    unfold Asum
    congr 1; funext l
    simp only [β]
    rw [show -2 * Real.pi * l / X = -(2 * Real.pi * l / X) by ring]
    ring
  set r := Real.exp (-(2 * Real.pi / X))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have : 0 < 2 * Real.pi / X := by have := Real.pi_pos; positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  -- pointwise bound for `β`
  have hβb' : ∀ l, ‖β l‖ ≤ K₁ * (if l = 0 then 0 else
      (l : ℝ) ^ (-(3 / 8 : ℝ)) * Real.exp (-(2 * Real.pi / X) * l)) := by
    intro l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [β]
    rw [if_neg (by omega)]
    simp only [β]
    rw [MixE.coeff_div_eq F l hl, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rw [show -(2 * Real.pi * l / X) = -(2 * Real.pi / X) * l by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK₁ l hl) (Real.exp_pos _).le
  have hβb : ∀ l, ‖β l‖ ≤ K₁ * r ^ l := by
    intro l
    refine (hβb' l).trans ?_
    split_ifs with h
    · simp; positivity
    · refine mul_le_mul_of_nonneg_left ?_ hK₁pos.le
      have h3 : Real.exp (-(2 * Real.pi / X) * l) = r ^ l := by
        simp only [r]; rw [← Real.exp_nat_mul]; ring_nf
      rw [h3]
      exact mul_le_of_le_one_left (pow_nonneg hr0 l)
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
          (by norm_num))
  have hsβ : Summable (fun l => ‖β l‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hβb
      ((summable_geometric_of_lt_one hr0 hr1).mul_left K₁)
  have hχ1 : ∀ (χ : DirichletCharacter ℂ (p ^ j)) (l : ℕ), ‖χ (l : ZMod (p ^ j))‖ ≤ 1 :=
    fun χ l => DirichletCharacter.norm_le_one χ _
  -- the sum as a single series
  set H : ℕ → ℂ := fun l => ∑ n ∈ idx p U, conj (c n) * ∑ χ ∈ Xs, χ (M : ZMod (p ^ j)) *
    tau χ ^ 2 * (χ⁻¹ (l : ZMod (p ^ j)) * conj (χ (n : ZMod (p ^ j))))
  have hHb : ∀ l, ‖H l‖ ≤ Sc * Gb := by
    intro l
    simp only [H, Sc, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (dual_char (M := M) p j hp hj hpM l n) (norm_nonneg _)
  have hHb0 : 0 ≤ Sc * Gb := (norm_nonneg _).trans (hHb 0)
  have hexp : ∑ χ ∈ Xs, ε * χ (M : ZMod (p ^ j)) * tau χ ^ 2 / ((p ^ j : ℕ) : ℂ) *
        Asum F χ⁻¹ X * conj (PU F w p χ U) =
      ε / ((p ^ j : ℕ) : ℂ) * ∑' l, β l * H l := by
    have hterm : ∀ χ ∈ Xs, ε * χ (M : ZMod (p ^ j)) * tau χ ^ 2 / ((p ^ j : ℕ) : ℂ) *
        Asum F χ⁻¹ X * conj (PU F w p χ U) = ε / ((p ^ j : ℕ) : ℂ) *
        ∑' l, β l * (χ (M : ZMod (p ^ j)) * tau χ ^ 2 * (χ⁻¹ (l : ZMod (p ^ j)) *
          conj (PU F w p χ U))) := by
      intro χ _
      rw [hA χ⁻¹, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun l => ?_
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Summable.tsum_finsetSum]
    · congr 1
      refine tsum_congr fun l => ?_
      simp only [H, ← Finset.mul_sum]
      congr 1
      simp only [PU, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun χ _ => ?_
      simp only [c, map_mul]; ring
    · intro χ _
      refine Summable.of_norm_bounded (hsβ.mul_right
        (‖tau χ‖ ^ 2 * ∑ n ∈ idx p U, ‖c n‖)) (fun l => ?_)
      simp only [norm_mul, norm_pow, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := hχ1 χ M
      have h2 : ‖χ⁻¹ (l : ZMod (p ^ j))‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      have h3 : ‖PU F w p χ U‖ ≤ ∑ n ∈ idx p U, ‖c n‖ := by
        unfold PU
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hχ1 χ n)
      have h4 : 0 ≤ ‖tau χ‖ ^ 2 := by positivity
      calc ‖χ (M : ZMod (p ^ j))‖ * ‖tau χ‖ ^ 2 * (‖χ⁻¹ (l : ZMod (p ^ j))‖ * ‖PU F w p χ U‖)
          ≤ 1 * ‖tau χ‖ ^ 2 * (1 * ∑ n ∈ idx p U, ‖c n‖) := by
            gcongr
      _ = _ := by ring
  have hsum : Summable (fun l => ‖β l * H l‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hHb l) (norm_nonneg _))
      (hsβ.mul_right (Sc * Gb))
  have hser : ‖∑' l, β l * H l‖ ≤ Sc * Gb * (K₁ * ((T₁ : ℝ) ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8) +
      Real.exp (-(2 * Real.pi / X) * T₁) * (1 + 1 / (2 * Real.pi / X)))) := by
    refine (norm_tsum_le_tsum_norm hsum).trans ?_
    refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun N => ?_
    calc ∑ l ∈ Finset.range N, ‖β l * H l‖ ≤ ∑ l ∈ Finset.range N, Sc * Gb * ‖β l‖ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hHb l) (norm_nonneg _)
      _ = Sc * Gb * (K₁ * ∑ l ∈ Finset.range N, ‖β l‖ / K₁) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK₁pos.le) hHb0
          refine dual_series X hX T₁ N _ (fun l => by positivity) (fun l => ?_)
          rw [div_le_iff₀ hK₁pos, mul_comm]
          exact hβb' l
  -- divide by `q |𝒳|`
  have hcard : ((Xs.card : ℕ) : ℝ) = (p : ℝ) ^ (j - 2) * (p - 1) := by
    rw [(Xchars_facts p hp j hj).1]; push_cast [Nat.cast_sub hpp.one_le]; ring
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hX0 : (0 : ℝ) < (p : ℝ) ^ (j - 2) * (p - 1) := by
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  rw [hexp, norm_div, norm_mul, norm_div, hε, Complex.norm_natCast, Complex.norm_natCast, hcard]
  rw [div_le_iff₀ hX0]
  have hq : (0 : ℝ) < ((p ^ j : ℕ) : ℝ) := by have := hpp.pos; positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hq]
  refine hser.trans (le_of_eq ?_)
  simp only [Gb]
  have hj2 : (p : ℝ) ^ j = (p : ℝ) ^ (j - 1) * p := by rw [← pow_succ]; congr 1; omega
  have hj3 : (p : ℝ) ^ (j - 1) = (p : ℝ) ^ (j - 2) * p := by rw [← pow_succ]; congr 1; omega
  have hj4 : (p : ℝ) ^ j = (p : ℝ) ^ (j - j / 2) * (p : ℝ) ^ (j / 2) := by
    rw [← pow_add]; congr 1; omega
  have hpj2 : (0 : ℝ) < (p : ℝ) ^ (j / 2) := by positivity
  push_cast
  field_simp
  rw [hj4, hj3]
  ring

end MixF

end MixSec


namespace AsymAux

/-- natural numbers eventually satisfy what large reals satisfy -/
lemma ev_nat {f : ℝ → Prop} (h : ∀ᶠ x in Filter.atTop, f x) : ∃ N : ℕ, ∀ p : ℕ, N ≤ p → f p := by
  have := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  exact Filter.eventually_atTop.mp this

lemma ev_rpow_ge (a K : ℝ) (ha : 0 < a) : ∀ᶠ x : ℝ in Filter.atTop, K ≤ x ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop K

lemma log_Zpar (p : ℕ) (β : ℝ) : Real.log (Zpar p β) = (p : ℝ) ^ β := by
  simp [Zpar]

/-- `K (1 + log x)² ≤ x^a` for large `x` -/
lemma ev_log_sq (a K : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in Filter.atTop, K * (1 + Real.log x) ^ 2 ≤ x ^ a := by
  set b := a / 4
  have hb : 0 < b := by positivity
  set K' := max K 0 * (1 + 1 / b) ^ 2
  filter_upwards [ev_rpow_ge (a / 2) K' (by positivity), Filter.eventually_ge_atTop 1] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h1 : Real.log x ≤ x ^ b / b := Real.log_le_rpow_div hx0.le hb
  have hxb : 1 ≤ x ^ b := Real.one_le_rpow hx1 hb.le
  have h2 : 1 + Real.log x ≤ x ^ b * (1 + 1 / b) := by
    rw [mul_add, mul_one, mul_one_div]; linarith
  have h3 : (1 + Real.log x) ^ 2 ≤ x ^ (a / 2) * (1 + 1 / b) ^ 2 := by
    calc (1 + Real.log x) ^ 2 ≤ (x ^ b * (1 + 1 / b)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      _ = x ^ (a / 2) * (1 + 1 / b) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 2; simp only [b]; push_cast; ring
  have h4 : K * (1 + Real.log x) ^ 2 ≤ max K 0 * (x ^ (a / 2) * (1 + 1 / b) ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h3 (le_max_right K 0))
  have h5 : x ^ a = x ^ (a / 2) * x ^ (a / 2) := by rw [← Real.rpow_add hx0]; ring_nf
  rw [h5]
  calc K * (1 + Real.log x) ^ 2 ≤ max K 0 * (x ^ (a / 2) * (1 + 1 / b) ^ 2) := h4
    _ = x ^ (a / 2) * K' := by ring
    _ ≤ x ^ (a / 2) * x ^ (a / 2) := mul_le_mul_of_nonneg_left hx (by positivity)

end AsymAux

namespace RepAux
open RankAux
open scoped Pointwise

/-- a cutoff function -/
noncomputable def cutW (x : ℝ) : ℝ := Real.smoothTransition (2 * (1 - x))

lemma isCutoff_cutW : IsCutoff cutW := by
  refine ⟨?_, fun x _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x _ hx => Real.smoothTransition.one_of_one_le (by linarith),
    fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  have : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => 2 * (1 - x)) := by fun_prop
  exact Real.smoothTransition.contDiff.comp this

/-- Cauchy–Davenport for finite sets of positive rationals. -/
lemma card_mul_ge {A B : Finset ℚ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hApos : ∀ a ∈ A, 0 < a) (hBpos : ∀ b ∈ B, 0 < b) :
    A.card + B.card ≤ (A * B).card + 1 := by
  set a₀ := A.max' hA
  set b₀ := B.min' hB
  have ha₀ : a₀ ∈ A := A.max'_mem hA
  have hb₀ : b₀ ∈ B := B.min'_mem hB
  have hb₀pos := hBpos b₀ hb₀
  have ha₀pos := hApos a₀ ha₀
  set X := A.image (· * b₀)
  set Y := B.image (a₀ * ·)
  have hX : X.card = A.card := Finset.card_image_of_injective _ (mul_left_injective₀ hb₀pos.ne')
  have hY : Y.card = B.card := Finset.card_image_of_injective _ (mul_right_injective₀ ha₀pos.ne')
  have hsub : X ∪ Y ⊆ A * B := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mul_mem_mul ha hb₀
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mul_mem_mul ha₀ hb
  have hint : X ∩ Y ⊆ {a₀ * b₀} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hx2
    have h1 : a ≤ a₀ := A.le_max' a ha
    have h2 : b₀ ≤ b := B.min'_le b hb
    have h3 : a * b₀ ≤ a₀ * b₀ := mul_le_mul_of_nonneg_right h1 hb₀pos.le
    have h4 : a₀ * b₀ ≤ a₀ * b := mul_le_mul_of_nonneg_left h2 ha₀pos.le
    rw [Finset.mem_singleton]
    have hab' : a₀ * b = a * b₀ := hab
    linarith
  have h1 := Finset.card_union_add_card_inter X Y
  have h2 := Finset.card_le_card hsub
  have h3 := (Finset.card_le_card hint).trans (Finset.card_singleton _).le
  omega

lemma card_pow_ge {T : Finset ℚ} (hT : T.Nonempty) (hTpos : ∀ a ∈ T, 0 < a) (n : ℕ) :
    n * (T.card - 1) + 1 ≤ (T ^ n).card ∧ (T ^ n).Nonempty ∧ ∀ x ∈ T ^ n, 0 < x := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hc := card_mul_ge h2 hT h3 hTpos
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ]
      have : 1 ≤ T.card := Finset.card_pos.mpr hT
      have e : (n + 1) * (T.card - 1) + 1 = n * (T.card - 1) + 1 + T.card - 1 := by
        rw [add_mul, one_mul]; omega
      omega
    · rw [pow_succ]; exact h2.mul hT
    · intro x hx
      rw [pow_succ] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
      exact mul_pos (h3 a ha) (hTpos b hb)


section RepAux
variable {p : ℕ} [hpf : Fact p.Prime]

lemma good_one : Good p 1 := by
  refine ⟨?_, ?_⟩
  · simpa using (Int.natCast_dvd_natCast.not.mpr hpf.out.not_dvd_one)
  · simpa using hpf.out.not_dvd_one

lemma rep_one (i : ℕ) : RankAux.Rep (p := p) i 1 1 := by simp [RankAux.Rep]

lemma good_neg {r : ℚ} (h : Good p r) : Good p (-r) := by
  refine ⟨?_, ?_⟩
  · rw [Rat.neg_num, dvd_neg]; exact h.1
  · rw [Rat.neg_den]; exact h.2

lemma rep_neg {i : ℕ} {r : ℚ} {η : (ZMod (p ^ i))ˣ} (h : RankAux.Rep i r η) : RankAux.Rep i (-r) (-η) := by
  unfold RankAux.Rep at h ⊢
  rw [Rat.neg_num, Rat.neg_den]
  push_cast; rw [h]; ring

lemma rep_unique {i : ℕ} {r : ℚ} {η η' : (ZMod (p ^ i))ˣ} (hg : Good p r) (h : RankAux.Rep i r η)
    (h' : RankAux.Rep i r η') : η = η' := by
  unfold RankAux.Rep at h h'
  have hu := den_isUnit (p := p) i hg.2
  ext
  exact hu.mul_right_cancel (h.symm.trans h')

lemma rep_reduce {i i' : ℕ} (hii : i' ≤ i) {r : ℚ} {η : (ZMod (p ^ i))ˣ} (h : RankAux.Rep i r η) :
    RankAux.Rep i' r (ZMod.unitsMap (pow_dvd_pow p hii) η) := by
  unfold RankAux.Rep at h ⊢
  have := congrArg (ZMod.castHom (pow_dvd_pow p hii) (ZMod (p ^ i'))) h
  rw [map_mul, map_intCast, map_natCast] at this
  simpa [ZMod.unitsMap] using this

lemma Delta_reduce {i i' : ℕ} (hii : i' ≤ i) {η : (ZMod (p ^ i))ˣ} (h : η ∈ Delta p i) :
    ZMod.unitsMap (pow_dvd_pow p hii) η ∈ Delta p i' := by
  rw [mem_Delta] at h ⊢
  rw [← map_pow, h, map_one]

lemma ratHeight_neg (r : ℚ) : ratHeight (-r) = ratHeight r := by
  simp [ratHeight, Rat.neg_num, Rat.neg_den]

lemma neg_mem_Delta' (hp2 : p ≠ 2) {i : ℕ} {η : (ZMod (p ^ i))ˣ} (h : η ∈ Delta p i) :
    -η ∈ Delta p i := by
  rw [mem_Delta] at h ⊢
  rw [Even.neg_pow (hpf.out.even_sub_one hp2), h]

/-- properties of the positive representatives -/
lemma pos_rep (hp2 : p ≠ 2) {i i' : ℕ} (hii : i' ≤ i) {H : ℝ} {r : ℚ} {η : (ZMod (p ^ i))ˣ}
    (hΔ : η ∈ Delta p i) (hH : ratHeight r ≤ H) (hg : Good p r) (hr : RankAux.Rep i r η) :
    0 < |r| ∧ Good p |r| ∧ ratHeight |r| ≤ H ∧ ∃ θ ∈ Delta p i', RankAux.Rep i' |r| θ := by
  have hr0 : r ≠ 0 := by
    intro h; apply hg.1; rw [h]; simp
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · rw [abs_of_neg hneg]
    refine ⟨by linarith, good_neg hg, by rwa [ratHeight_neg], _,
      Delta_reduce hii (neg_mem_Delta' hp2 hΔ), rep_reduce hii (rep_neg hr)⟩
  · rw [abs_of_pos hpos]
    exact ⟨hpos, hg, hH, _, Delta_reduce hii hΔ, rep_reduce hii hr⟩

/-- **Amplification set** (§6): from `R` tame residues modulo `p^i` with representatives of
height `≤ H`, the products of `k` positive representatives give at least `k(|R|/2 - 1) + 1`
distinct tame residues modulo `p^{i'}` with representatives of height `≤ H^k`. -/
lemma amplify_set (hp2 : p ≠ 2) (i i' : ℕ) (hii : i' ≤ i) (H : ℝ) (hH : 1 ≤ H) (k : ℕ)
    (hk : 1 ≤ k) (hHk : H ^ k ≤ ((p : ℝ) ^ i') ^ (1 / 100 : ℝ)) (hQ : 4 < (p : ℝ) ^ i')
    (R : Finset (ZMod (p ^ i))ˣ) (hR : ∀ η ∈ R, η ∈ Delta p i ∧ HasRepOfHeight p i η H) :
    ∃ 𝒜 : Finset (ZMod (p ^ i'))ˣ, (∀ ξ ∈ 𝒜, ξ ∈ Delta p i' ∧
      HasRepOfHeight p i' ξ (((p : ℝ) ^ i') ^ (1 / 100 : ℝ))) ∧
      (k : ℝ) * (R.card / 2 - 1) + 1 ≤ 𝒜.card := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hR0 : R = ∅
  · refine ⟨∅, by simp, ?_⟩
    simp only [hR0, Finset.card_empty, Nat.cast_zero]; linarith
  have hRne : R.Nonempty := Finset.ne_empty_iff_nonempty.mp hR0
  have hrep : ∀ η ∈ R, ∃ r : ℚ, ratHeight r ≤ H ∧ Good p r ∧ RankAux.Rep i r η := fun η hη => by
    obtain ⟨r, h1, h2, h3, h4⟩ := (hR η hη).2
    exact ⟨r, h1, ⟨h2, h3⟩, h4⟩
  choose! r hrH hrG hrR using hrep
  set T := R.image (fun η => |r η|) with hTdef
  have hT : ∀ x ∈ T, 0 < x ∧ Good p x ∧ ratHeight x ≤ H ∧ ∃ θ ∈ Delta p i', RankAux.Rep i' x θ := by
    intro x hx
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hx
    exact pos_rep hp2 hii (hR η hη).1 (hrH η hη) (hrG η hη) (hrR η hη)
  have hTne : T.Nonempty := hRne.image _
  -- `|R| ≤ 2|T|`
  have hRT : R.card ≤ 2 * T.card := by
    apply Finset.card_le_mul_card_image
    intro x hx
    obtain ⟨η₀, hη₀, rfl⟩ := Finset.mem_image.mp hx
    have hsub : R.filter (fun η => |r η| = |r η₀|) ⊆ {η₀, -η₀} := by
      intro η hη
      obtain ⟨hηR, heq⟩ := Finset.mem_filter.mp hη
      rcases abs_eq_abs.mp heq with h | h
      · have := rep_unique (hrG η₀ hη₀) (h ▸ hrR η hηR) (hrR η₀ hη₀)
        simp [this]
      · have h1 : RankAux.Rep i (-r η₀) η := h ▸ hrR η hηR
        have := rep_unique (good_neg (hrG η₀ hη₀)) h1 (rep_neg (hrR η₀ hη₀))
        simp [this]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  -- the products
  have hS : ∀ n : ℕ, ∀ x ∈ T ^ n, Good p x ∧ ratHeight x ≤ H ^ n ∧ ∃ θ ∈ Delta p i', RankAux.Rep i' x θ := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero, Finset.mem_one] at hx
      subst hx
      exact ⟨good_one, by rw [ratHeight_one, pow_zero], 1, one_mem _, rep_one i'⟩
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
      obtain ⟨ga, Ha, θa, hθa, ra⟩ := ih a ha
      obtain ⟨-, gb, Hb, θb, hθb, rb⟩ := hT b hb
      refine ⟨ga.mul gb, ?_, θa * θb, mul_mem hθa hθb, RankAux.Rep.mul i' ga gb ra rb⟩
      calc ratHeight (a * b) ≤ ratHeight a * ratHeight b := ratHeight_mul_le a b
        _ ≤ H ^ n * H := mul_le_mul Ha Hb (by linarith [one_le_ratHeight b]) (by positivity)
        _ = H ^ (n + 1) := (pow_succ _ _).symm
  have hθ : ∀ x ∈ T ^ k, ∃ θ ∈ Delta p i', RankAux.Rep i' x θ := fun x hx => (hS k x hx).2.2
  choose! θ hθΔ hθR using hθ
  have hHk4 : H ^ k ≤ ((p : ℝ) ^ i') ^ (1 / 4 : ℝ) := by
    refine hHk.trans (Real.rpow_le_rpow_of_exponent_le ?_ (by norm_num))
    linarith
  have hinj : Set.InjOn θ ((T ^ k : Finset ℚ) : Set ℚ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    have hx' := hS k x hx
    have hy' := hS k y hy
    exact eq_of_rep i' hQ (hθR x hx) (hxy ▸ hθR y hy) (hx'.2.1.trans hHk4) (hy'.2.1.trans hHk4)
  refine ⟨(T ^ k).image θ, ?_, ?_⟩
  · intro ξ hξ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hξ
    obtain ⟨g, Hx, -⟩ := hS k x hx
    exact ⟨hθΔ x hx, x, Hx.trans hHk, g.1, g.2, hθR x hx⟩
  · rw [Finset.card_image_of_injOn hinj]
    obtain ⟨hcard, -, -⟩ := card_pow_ge hTne (fun x hx => (hT x hx).1) k
    have hT1 : 1 ≤ T.card := Finset.card_pos.mpr hTne
    have h1 : ((k * (T.card - 1) + 1 : ℕ) : ℝ) ≤ ((T ^ k).card : ℝ) := by exact_mod_cast hcard
    push_cast [Nat.cast_sub hT1] at h1
    have h2 : (R.card : ℝ) ≤ 2 * T.card := by exact_mod_cast hRT
    nlinarith

end RepAux

end RepAux

namespace Lemma2Aux
open ComplexConjugate

lemma conj_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]
  exact (Circle.coe_inv_eq_conj _).symm.trans (Circle.coe_inv _)

/-- the correlation identity: `𝔼_a S°(a) \overline{T_U(a)} = (p-1)/Ω · 𝔼_χ L(E,χ,1) \overline{P_U(χ)}` -/
lemma corr_identity (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (hF : E.IsNewformOf F) (p : ℕ) [hpf : Fact p.Prime] (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j)
    (w : ℝ → ℝ) (U : ℝ) :
    (∑ a : (ZMod (p ^ j))ˣ, (Scirc E F p j a : ℂ) * conj (TU F w p j U (a : ZMod (p ^ j)))) /
        Fintype.card (ZMod (p ^ j))ˣ =
      ((p : ℂ) - 1) / (period E : ℂ) *
        ((∑ χ ∈ Xchars p j, twistedL F χ * conj (PU F w p χ U)) / (Xchars p j).card) := by
  set q := p ^ j
  set Δs := (Delta p j : Set (ZMod q)ˣ).toFinset
  set c : ℕ → ℂ := fun n => lam F n / Real.sqrt n * w (n / U)
  have hc : ∀ n, conj (c n) = conj (lam F n) / Real.sqrt n * w (n / U) := fun n => by
    simp [c, map_div₀, Complex.conj_ofReal]
  -- the integer `N(η, n)` with `N ≡ ηn`
  set N : (ZMod q)ˣ → ℕ → ℤ := fun η n => (((η : ZMod q) * n).val : ℤ)
  have hN : ∀ η n, ((N η n : ℤ) : ZMod q) = (η : ZMod q) * n := fun η n => by
    simp [N]
  have hconjT : ∀ a : (ZMod q)ˣ, conj (TU F w p j U (a : ZMod q)) =
      ∑ η ∈ Δs, ∑ n ∈ idx p U, conj (c n) *
        ZMod.stdAddChar (-(a : ZMod q) * ((N η n : ℤ) : ZMod q)) := by
    intro a
    simp only [TU, map_sum, map_mul, hN]
    refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun n _ => ?_
    rw [conj_stdAddChar]
    simp only [c, map_mul]
    congr 1
    ring_nf
  have hG0 : (Fintype.card (ZMod q)ˣ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hf3 := fun n => (fourier E F hF p hp j hj).2.2 n
  -- swap the sums
  have hswap : ∑ a : (ZMod q)ˣ, (Scirc E F p j a : ℂ) * conj (TU F w p j U (a : ZMod q)) =
      ∑ η ∈ Δs, ∑ n ∈ idx p U, conj (c n) * ∑ a : (ZMod q)ˣ, (Scirc E F p j a : ℂ) *
        ZMod.stdAddChar (-(a : ZMod q) * ((N η n : ℤ) : ZMod q)) := by
    simp_rw [hconjT, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hswap, Finset.sum_div]
  have hstep : ∀ η ∈ Δs, ∀ n, conj (c n) * (∑ a : (ZMod q)ˣ, (Scirc E F p j a : ℂ) *
        ZMod.stdAddChar (-(a : ZMod q) * ((N η n : ℤ) : ZMod q))) =
      conj (c n) * (Fintype.card (ZMod q)ˣ : ℂ) * (1 / (period E : ℂ) *
        ((∑ χ ∈ Xchars p j, χ⁻¹ (n : ZMod q) * twistedL F χ) / (Xchars p j).card)) := by
    intro η hη n
    have h := hf3 (N η n)
    rw [div_eq_iff hG0] at h
    rw [h, hN]
    have hχinv : ∀ χ ∈ Xchars p j, χ⁻¹ ((η : ZMod q) * n) = χ⁻¹ (n : ZMod q) := by
      intro χ hχ
      have htriv : χ (η : ZMod q) = 1 := by
        have := (by simpa [Xchars] using hχ : χ.IsPrimitive ∧ ∀ η ∈ Delta p j, χ (η : ZMod q) = 1)
        exact this.2 η (by simpa [Δs] using hη)
      rw [map_mul, MulChar.inv_apply_eq_inv', htriv, inv_one, one_mul]
    rw [Finset.sum_congr rfl fun χ hχ' => by rw [hχinv χ hχ']]
    ring
  set B : ℕ → ℂ := fun n => 1 / (period E : ℂ) *
    ((∑ χ ∈ Xchars p j, χ⁻¹ (n : ZMod q) * twistedL F χ) / (Xchars p j).card)
  have hinner : ∀ η ∈ Δs, (∑ n ∈ idx p U, conj (c n) * ∑ a : (ZMod q)ˣ, (Scirc E F p j a : ℂ) *
      ZMod.stdAddChar (-(a : ZMod q) * ((N η n : ℤ) : ZMod q))) / Fintype.card (ZMod q)ˣ =
      ∑ n ∈ idx p U, conj (c n) * B n := by
    intro η hη
    rw [Finset.sum_congr rfl fun n _ => hstep η hη n, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [B]
    field_simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
    FourierAux.card_Delta_finset j (by omega)]
  have hPU : ∀ χ : DirichletCharacter ℂ q, conj (PU F w p χ U) =
      ∑ n ∈ idx p U, conj (c n) * χ⁻¹ (n : ZMod q) := by
    intro χ
    simp only [PU, map_sum, map_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← MulChar.star_apply' χ]
    simp only [c, map_mul]
    rfl
  simp_rw [hPU]
  simp only [B, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Hölder's inequality in the form used: `(Σ fg)⁴ ≤ (Σ f)² (Σ f²) (Σ g⁴)` for `f, g ≥ 0`
(two applications of Cauchy–Schwarz). -/
lemma holder_four {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ s, f i * g i) ^ 4 ≤ (∑ i ∈ s, f i) ^ 2 * (∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, g i ^ 4 := by
  have h1 : (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, f i * g i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (f i))
      (fun i => Real.sqrt (f i) * g i)
    have e1 : ∀ i, Real.sqrt (f i) * (Real.sqrt (f i) * g i) = f i * g i := fun i => by
      rw [← mul_assoc, Real.mul_self_sqrt (hf i)]
    have e2 : ∀ i, Real.sqrt (f i) ^ 2 = f i := fun i => Real.sq_sqrt (hf i)
    have e3 : ∀ i, (Real.sqrt (f i) * g i) ^ 2 = f i * g i ^ 2 := fun i => by
      rw [mul_pow, Real.sq_sqrt (hf i)]
    simpa only [e1, e2, e3] using this
  have h2 : (∑ i ∈ s, f i * g i ^ 2) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, g i ^ 4 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s f (fun i => g i ^ 2)
    simpa only [← pow_mul] using this
  have hA : 0 ≤ ∑ i ∈ s, f i * g i := Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (hg i)
  have hB : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ => hf i
  have hC : 0 ≤ ∑ i ∈ s, f i * g i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (pow_nonneg (hg i) 2)
  calc (∑ i ∈ s, f i * g i) ^ 4 = ((∑ i ∈ s, f i * g i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, f i) * ∑ i ∈ s, f i * g i ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = (∑ i ∈ s, f i) ^ 2 * (∑ i ∈ s, f i * g i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, f i) ^ 2 * ((∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, g i ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- the fourth moment over units is at most `q/|G|` times `J` -/
lemma units_fourth_le {q : ℕ} [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ a : (ZMod q)ˣ, g a ≤ ∑ x : ZMod q, g x := by
  have : ∑ a : (ZMod q)ˣ, g a = ∑ x ∈ Finset.univ.map ⟨Units.val, Units.val_injective⟩, g x := by
    rw [Finset.sum_map]; rfl
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hg x

end Lemma2Aux

/-! ## §5. Counting the contributing quadruples -/


/-- §5: `R₀`: the number of tame residues modulo `Q = p^{⌊j/2⌋}` admitting a rational
representative of height `≤ 6Z³`. -/
def R0 (p j : ℕ) [Fact p.Prime] (β : ℝ) : ℕ :=
  (Finset.univ.filter (fun η : (ZMod (p ^ (j / 2)))ˣ =>
    η ∈ Delta p (j / 2) ∧ HasRepOfHeight p (j / 2) η (6 * Zpar p β ^ 3))).card


namespace Up4A
open ComplexConjugate

variable {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (p j : ℕ) [hpf : Fact p.Prime] (β : ℝ)

/-- the coefficient `c_n = λ_f(n) n^{-1/2} (w(n/Z) − w(n/Y))` -/
noncomputable def cc (n : ℕ) : ℂ :=
  lam F n / Real.sqrt n * (w (n / Zpar p β) - w (n / Ypar p β))

/-- the summand `F_η(a)` of `T_Z − T_Y` with frequency multiplier `η` -/
noncomputable def Fe (η : (ZMod (p ^ j))ˣ) (a : ZMod (p ^ j)) : ℂ :=
  ∑ n ∈ idx p (Zpar p β), cc F w p β n *
    ZMod.stdAddChar (a * (η : ZMod (p ^ j)) * (n : ZMod (p ^ j)))

/-- `Δ` as a finset -/
noncomputable def Ds : Finset (ZMod (p ^ j))ˣ := (Delta p j : Set (ZMod (p ^ j))ˣ).toFinset

/-- the tuple average `t(η) = q⁻¹ Σ_a ∏_k F_{η_k}(a)` -/
noncomputable def tt (η : Fin 4 → (ZMod (p ^ j))ˣ) : ℂ :=
  (∑ a : ZMod (p ^ j), ∏ k, Fe F w p j β (η k) a) / (p ^ j : ℂ)

lemma Ypar_le_Zpar (hβ : 0 < β) : Ypar p β ≤ Zpar p β := by
  unfold Ypar Zpar
  apply Real.exp_le_exp.mpr
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpf.out.one_lt.le) (by linarith)

lemma Ypar_pos : 0 < Ypar p β := Real.exp_pos _

/-- `T_Z − T_Y = Σ_{η ∈ Δ} F_η` -/
lemma TU_sub_eq (hβ : 0 < β) (hw : IsCutoff w) (a : ZMod (p ^ j)) :
    TU F w p j (Zpar p β) a - TU F w p j (Ypar p β) a = ∑ η ∈ Ds p j, Fe F w p j β η a := by
  unfold TU
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hsub : idx p (Ypar p β) ⊆ idx p (Zpar p β) := by
    intro n hn
    simp only [idx, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_le_floor (Ypar_le_Zpar p β hβ))⟩, hn.2⟩
  rw [Finset.sum_subset hsub (f := fun n => lam F n / Real.sqrt n * w (n / Ypar p β) *
    ZMod.stdAddChar (a * (η : ZMod (p ^ j)) * (n : ZMod (p ^ j)))) ?_]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [cc]; push_cast; ring
  · intro n hnZ hnY
    have hnY' : Ypar p β < n := by
      simp only [idx, Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hnY hnZ
      by_contra h
      push Not at h
      exact absurd (hnY (⟨hnZ.1.1, Nat.le_floor h⟩)) (not_not.mpr hnZ.2)
    have : w (n / Ypar p β) = 0 :=
      hw.2.2.2 _ ((one_le_div (Ypar_pos p β)).mpr hnY'.le)
    simp [this]

/-- the coefficients of an attached newform are real -/
lemma coeffF_conj {E : WeierstrassCurve ℚ} (hF : E.IsNewformOf F) (n : ℕ) :
    conj (coeffF F n) = coeffF F n := by
  have h := F.qExpansion_coeff_conj n
  rw [F.conj_eq_self_of_χ_eq_one hF.1] at h
  exact h.symm

lemma cc_conj {E : WeierstrassCurve ℚ} (hF : E.IsNewformOf F) (n : ℕ) :
    conj (cc F w p β n) = cc F w p β n := by
  simp only [cc, lam, map_mul, map_div₀, map_sub, Complex.conj_ofReal, coeffF_conj F hF]

lemma Fe_conj {E : WeierstrassCurve ℚ} (hF : E.IsNewformOf F) (η : (ZMod (p ^ j))ˣ)
    (a : ZMod (p ^ j)) : conj (Fe F w p j β η a) = Fe F w p j β (-η) a := by
  simp only [Fe, map_sum, map_mul, cc_conj F w p β hF]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Lemma2Aux.conj_stdAddChar, Units.val_neg]
  congr 2
  ring

lemma neg_mem_Ds (hp2 : p ≠ 2) {η : (ZMod (p ^ j))ˣ} (h : η ∈ Ds p j) : -η ∈ Ds p j := by
  simp only [Ds, Set.mem_toFinset, SetLike.mem_coe] at h ⊢
  exact RepAux.neg_mem_Delta' hp2 h

/-- `T_Z − T_Y` is real -/
lemma S_conj {E : WeierstrassCurve ℚ} (hF : E.IsNewformOf F) (hp2 : p ≠ 2) (a : ZMod (p ^ j)) :
    conj (∑ η ∈ Ds p j, Fe F w p j β η a) = ∑ η ∈ Ds p j, Fe F w p j β η a := by
  rw [map_sum]
  simp_rw [Fe_conj F w p j β hF]
  exact Finset.sum_nbij' (fun η => -η) (fun η => -η) (fun η hη => neg_mem_Ds p j hp2 hη)
    (fun η hη => neg_mem_Ds p j hp2 hη) (fun η _ => neg_neg η) (fun η _ => neg_neg η)
    (fun η _ => rfl)

lemma norm_pow_four_of_conj {z : ℂ} (h : conj z = z) : ((‖z‖ : ℝ) : ℂ) ^ 4 = z ^ 4 := by
  have hz : ((z.re : ℝ) : ℂ) = z := Complex.conj_eq_iff_re.mp h
  rw [← hz, Complex.norm_real, Real.norm_eq_abs]
  rw [show ((|z.re| : ℝ) : ℂ) ^ 4 = (((|z.re| ^ 4 : ℝ)) : ℂ) by push_cast; ring,
    show (|z.re| ^ 4 : ℝ) = z.re ^ 4 from (Even.pow_abs ⟨2, rfl⟩ _)]
  push_cast; ring

lemma addChar_sum {N : ℕ} {ι : Type*} (ψ : AddChar (ZMod N) ℂ) (s : Finset ι) (f : ι → ZMod N) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, ih, Finset.prod_insert hi]

/-- **(A3)** `J = Σ_{η ∈ Δ⁴} t(η)` -/
lemma fourthMoment_eq {E : WeierstrassCurve ℚ} (hF : E.IsNewformOf F) (hp2 : p ≠ 2) (hβ : 0 < β)
    (hw : IsCutoff w) :
    (fourthMoment F w p j β : ℂ) = ∑ η ∈ Fintype.piFinset (fun _ : Fin 4 => Ds p j), tt F w p j β η := by
  unfold fourthMoment tt
  push_cast
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TU_sub_eq F w p j β hβ hw a, norm_pow_four_of_conj (S_conj F w p j β hF hp2 a)]
  rw [show (∑ η ∈ Ds p j, Fe F w p j β η a) ^ 4 = ∏ _k : Fin 4, ∑ η ∈ Ds p j, Fe F w p j β η a by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  rw [Finset.prod_univ_sum]

/-- **(A4)** orthogonality: `t(η) = Σ_{n ∈ idx⁴, Σ η_k n_k ≡ 0} ∏ c_{n_k}` -/
lemma tt_eq (η : Fin 4 → (ZMod (p ^ j))ˣ) :
    tt F w p j β η = ∑ n ∈ Fintype.piFinset (fun _ : Fin 4 => idx p (Zpar p β)),
      (∏ k, cc F w p β (n k)) *
        (if ∑ k, (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j)) = 0 then 1 else 0) := by
  unfold tt Fe
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : ∀ a : ZMod (p ^ j), ∏ k, cc F w p β (n k) *
      ZMod.stdAddChar (a * (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j))) =
      (∏ k, cc F w p β (n k)) *
        ZMod.stdAddChar (a * ∑ k, (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j))) := by
    intro a
    rw [Finset.prod_mul_distrib, Finset.mul_sum, addChar_sum]
    simp_rw [mul_assoc]
  simp_rw [e]
  rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  have hq : ((p ^ j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hpf.out.pos j).ne'
  split_ifs with h
  · rw [ZMod.card, mul_one]; push_cast
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast hpf.out.ne_zero))
  · simp

lemma amgm4 (x : Fin 4 → ℝ) (hx : ∀ k, 0 ≤ x k) : ∏ k, x k ≤ (∑ k, x k ^ 4) / 4 := by
  simp only [Fin.prod_univ_four, Fin.sum_univ_four]
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  have e1 : x 0 * x 1 ≤ (x 0 ^ 2 + x 1 ^ 2) / 2 := by nlinarith [sq_nonneg (x 0 - x 1)]
  have e2 : x 2 * x 3 ≤ (x 2 ^ 2 + x 3 ^ 2) / 2 := by nlinarith [sq_nonneg (x 2 - x 3)]
  have e3 : x 0 * x 1 * x 2 * x 3 ≤ ((x 0 * x 1) ^ 2 + (x 2 * x 3) ^ 2) / 2 := by
    nlinarith [sq_nonneg (x 0 * x 1 - x 2 * x 3)]
  have e4 : (x 0 * x 1) ^ 2 ≤ (x 0 ^ 4 + x 1 ^ 4) / 2 := by nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2)]
  have e5 : (x 2 * x 3) ^ 2 ≤ (x 2 ^ 4 + x 3 ^ 4) / 2 := by nlinarith [sq_nonneg (x 2 ^ 2 - x 3 ^ 2)]
  linarith

/-- **(A5)** `|t(η)| ≤ ¼ Σ_k q⁻¹ Σ_a |F_{η_k}(a)|⁴` -/
lemma norm_tt_le (η : Fin 4 → (ZMod (p ^ j))ˣ) :
    ‖tt F w p j β η‖ ≤
      (∑ k, (∑ a : ZMod (p ^ j), ‖Fe F w p j β (η k) a‖ ^ 4) / (p ^ j : ℝ)) / 4 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (by exact_mod_cast hpf.out.pos) j
  unfold tt
  rw [norm_div, show ‖((p : ℂ) ^ j)‖ = (p : ℝ) ^ j by
    rw [norm_pow, Complex.norm_natCast]]
  rw [div_le_iff₀ hq]
  calc ‖∑ a : ZMod (p ^ j), ∏ k, Fe F w p j β (η k) a‖
      ≤ ∑ a : ZMod (p ^ j), ∏ k, ‖Fe F w p j β (η k) a‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp_rw [norm_prod]
    _ ≤ ∑ a : ZMod (p ^ j), (∑ k, ‖Fe F w p j β (η k) a‖ ^ 4) / 4 :=
        Finset.sum_le_sum fun a _ => amgm4 _ fun k => norm_nonneg _
    _ = (∑ k, (∑ a : ZMod (p ^ j), ‖Fe F w p j β (η k) a‖ ^ 4) / (p : ℝ) ^ j) / 4 *
          (p : ℝ) ^ j := by
        rw [← Finset.sum_div, Finset.sum_comm, ← Finset.sum_div]
        field_simp

lemma norm_cc_le (hw : IsCutoff w) (n : ℕ) : ‖cc F w p β n‖ ≤ ‖lam F n‖ / Real.sqrt n := by
  unfold cc
  rw [norm_mul, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hZ := hw.2.1 (n / Zpar p β) (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have hY := hw.2.1 (n / Ypar p β) (div_nonneg (Nat.cast_nonneg _) (Ypar_pos p β).le)
  have : |w (n / Zpar p β) - w (n / Ypar p β)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc ‖lam F n‖ / Real.sqrt n * |w (n / Zpar p β) - w (n / Ypar p β)|
      ≤ ‖lam F n‖ / Real.sqrt n * 1 := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := mul_one _

lemma cc_eq_zero (hβ : 0 < β) (hw : IsCutoff w) (n : ℕ) (hn : (n : ℝ) ≤ Ypar p β / 2) :
    cc F w p β n = 0 := by
  have hY := Ypar_pos p β
  have hYZ := Ypar_le_Zpar p β hβ
  have h1 : w (n / Ypar p β) = 1 :=
    hw.2.2.1 _ (by positivity) (by rw [div_le_iff₀ hY]; linarith)
  have h2 : w (n / Zpar p β) = 1 :=
    hw.2.2.1 _ (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (by
      rw [div_le_iff₀ (lt_of_lt_of_le hY hYZ)]; linarith)
  simp [cc, h1, h2]

/-- the pointwise bound `|λ_f(n)| ≤ C d(n)²`, from `line_bound` at `a = b = n`, `H = H' = 1` -/
lemma lam_bound {E : WeierstrassCurve ℚ} [E.IsElliptic] (hF : E.IsNewformOf F) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := line_bound E F hF
  have key : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ^ 2 ≤ C * (n.divisors.card : ℝ) ^ 4 := by
    intro n hn
    have h := hC n n hn hn 1 1 le_rfl le_rfl
    have hs : (Finset.Icc 1 ⌊(1 : ℝ)⌋₊).filter (fun l : ℕ => (1 : ℝ) ≤ (l : ℝ)) = {1} := by
      ext l; simp [Nat.floor_one]
      omega
    rw [hs, Finset.sum_singleton, mul_one, Nat.cast_one, div_one, norm_mul, div_one,
      Real.log_one, add_zero, mul_one] at h
    calc ‖lam F n‖ ^ 2 = ‖lam F n‖ * ‖lam F n‖ := sq _
      _ ≤ C * (n.divisors.card : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2 := h
      _ = C * (n.divisors.card : ℝ) ^ 4 := by ring
  have hC0 : 0 ≤ C := by
    have := key 1 le_rfl
    simp at this
    nlinarith [norm_nonneg (lam F 1)]
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun n hn => ?_⟩
  have h := key n hn
  rw [show C * (n.divisors.card : ℝ) ^ 4 = (Real.sqrt C * (n.divisors.card : ℝ) ^ 2) ^ 2 by
    rw [mul_pow, Real.sq_sqrt hC0]; ring] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- **(A6)** `|t(η)| ≤ C (log Z)²` for `η ∈ Δ⁴`, given (individual) at `p, j` -/
lemma tt_le (C : ℝ) (hind : ∀ η ∈ Delta p j,
      (∑ a : ZMod (p ^ j), ‖∑ n ∈ idx p (Zpar p β),
          lam F n / Real.sqrt n * (w (n / Zpar p β) - w (n / Ypar p β)) *
            ZMod.stdAddChar (a * (η : ZMod (p ^ j)) * (n : ZMod (p ^ j)))‖ ^ 4) / (p ^ j : ℝ) ≤
        C * Real.log (Zpar p β) ^ 2)
    (η : Fin 4 → (ZMod (p ^ j))ˣ) (hη : ∀ k, η k ∈ Delta p j) :
    ‖tt F w p j β η‖ ≤ C * Real.log (Zpar p β) ^ 2 := by
  refine (norm_tt_le F w p j β η).trans ?_
  have h : ∀ k, (∑ a : ZMod (p ^ j), ‖Fe F w p j β (η k) a‖ ^ 4) / (p ^ j : ℝ) ≤
      C * Real.log (Zpar p β) ^ 2 := fun k => hind (η k) (hη k)
  calc (∑ k, (∑ a : ZMod (p ^ j), ‖Fe F w p j β (η k) a‖ ^ 4) / (p ^ j : ℝ)) / 4
      ≤ (∑ _k : Fin 4, C * Real.log (Zpar p β) ^ 2) / 4 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => h k) (by norm_num)
    _ = C * Real.log (Zpar p β) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

end Up4A

namespace Up4B
open Up4A

variable (p j : ℕ) [hpf : Fact p.Prime] (B : ℝ)

/-- reduction from `q = p^j` to `Q = p^{⌊j/2⌋}` -/
noncomputable def red : (ZMod (p ^ j))ˣ →* (ZMod (p ^ (j / 2)))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p (Nat.div_le_self j 2))

/-- one-sided closeness: `η'/η` has a representative of height `≤ p^B` modulo `Q` -/
def Cl1 (η η' : (ZMod (p ^ j))ˣ) : Prop :=
  HasRepOfHeight p (j / 2) (red p j (η' * η⁻¹)) ((p : ℝ) ^ B)

/-- closeness of two entries (symmetric) -/
def Cl (η η' : (ZMod (p ^ j))ˣ) : Prop := Cl1 p j B η η' ∨ Cl1 p j B η' η

lemma Cl_comm {η η' : (ZMod (p ^ j))ˣ} : Cl p j B η η' ↔ Cl p j B η' η := Or.comm

/-- the residues of `Δ` modulo `Q` with a representative of height `≤ p^B` -/
noncomputable def RB : Finset (ZMod (p ^ (j / 2)))ˣ :=
  Finset.univ.filter (fun ξ => ξ ∈ Delta p (j / 2) ∧ HasRepOfHeight p (j / 2) ξ ((p : ℝ) ^ B))

lemma red_injOn (hj : 2 ≤ j) : Set.InjOn (red p j) (Delta p j) :=
  (delta_reduction_bijective p (j / 2) j (by omega) (Nat.div_le_self j 2)).injOn

lemma red_mem (η : (ZMod (p ^ j))ˣ) (h : η ∈ Delta p j) : red p j η ∈ Delta p (j / 2) :=
  RepAux.Delta_reduce (Nat.div_le_self j 2) h

/-- each entry has at most `2|RB|` close partners -/
lemma card_Cl_le (hj : 2 ≤ j) (η : (ZMod (p ^ j))ˣ) (hη : η ∈ Delta p j) :
    ((Ds p j).filter (fun η' => Cl p j B η η')).card ≤ 2 * (RB p j B).card := by
  have hsub : (Ds p j).filter (fun η' => Cl p j B η η') ⊆
      (Ds p j).filter (fun η' => Cl1 p j B η η') ∪ (Ds p j).filter (fun η' => Cl1 p j B η' η) := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    rcases h2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, h⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have hΔ : ∀ η' ∈ Ds p j, η' ∈ Delta p j := fun η' h => by simpa [Ds] using h
  have h1 : ((Ds p j).filter (fun η' => Cl1 p j B η η')).card ≤ (RB p j B).card := by
    refine Finset.card_le_card_of_injOn (fun η' => red p j (η' * η⁻¹)) ?_ ?_
    · intro η' hη'
      obtain ⟨hD, hc⟩ := Finset.mem_filter.mp hη'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        red_mem p j _ (mul_mem (hΔ η' hD) (inv_mem hη)), hc⟩
    · intro a ha b hb hab
      have ha' := hΔ a (Finset.mem_filter.mp ha).1
      have hb' := hΔ b (Finset.mem_filter.mp hb).1
      have : red p j a = red p j b := by
        have := congrArg (· * red p j η) hab
        simpa [map_mul] using this
      exact red_injOn p j hj ha' hb' this
  have h2 : ((Ds p j).filter (fun η' => Cl1 p j B η' η)).card ≤ (RB p j B).card := by
    refine Finset.card_le_card_of_injOn (fun η' => red p j (η * η'⁻¹)) ?_ ?_
    · intro η' hη'
      obtain ⟨hD, hc⟩ := Finset.mem_filter.mp hη'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        red_mem p j _ (mul_mem hη (inv_mem (hΔ η' hD))), hc⟩
    · intro a ha b hb hab
      have ha' := hΔ a (Finset.mem_filter.mp ha).1
      have hb' := hΔ b (Finset.mem_filter.mp hb).1
      have : red p j a⁻¹ = red p j b⁻¹ := by
        have := congrArg (red p j η⁻¹ * ·) hab
        simpa [map_mul, ← mul_assoc] using this
      have := red_injOn p j hj (inv_mem ha') (inv_mem hb') this
      exact inv_injective this
  omega

/-- `|RB| ≪ (1 + B log p)²`: the representatives are tame of rank `≤ 2` (`tame_rank_le_two`),
so height packing applies -/
lemma card_RB_le (s c₁ c₂ : ℝ) (hs : 1 / 3 < s ∧ s < 1) (hc : 0 < c₁ ∧ c₁ ≤ c₂) (hB : 0 < B) :
    ∃ C : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → ((RB p j B).card : ℝ) ≤ C * (1 + B * Real.log p) ^ 2 := by
  obtain ⟨P₀, hrank⟩ := tame_rank_le_two s c₁ c₂ (1 / 3) (1 / 2) B hs hc ⟨by norm_num, by norm_num⟩ hB
  obtain ⟨Chp, hChp⟩ := height_packing 1 2
  refine ⟨Chp, P₀, fun p _ hp j hj hsc => ?_⟩
  set i := j / 2 with hidef
  have hi1 : (1 / 3 : ℝ) * j ≤ i := by
    have : j ≤ 3 * i := by omega
    have : (j : ℝ) ≤ 3 * i := by exact_mod_cast this
    linarith
  have hi2 : (i : ℝ) ≤ 1 / 2 * j := by
    have : 2 * i ≤ j := by omega
    have : (2 * i : ℝ) ≤ j := by exact_mod_cast this
    linarith
  have hr := hrank p hp j i hsc hi1 hi2
  have hrep : ∀ ξ ∈ RB p j B, ∃ r : ℚ, ratHeight r ≤ (p : ℝ) ^ B ∧ RankAux.Good p r ∧
      RankAux.Rep i r ξ := fun ξ hξ => by
    obtain ⟨r, h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hξ).2.2
    exact ⟨r, h1, ⟨h2, h3⟩, h4⟩
  choose! r hrH hrG hrR using hrep
  set S := (RB p j B).image r
  have hinj : Set.InjOn r (RB p j B : Set (ZMod (p ^ i))ˣ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    exact RepAux.rep_unique (hrG a ha) (hrR a ha) (hab ▸ hrR b hb)
  have hcard : S.card = (RB p j B).card := Finset.card_image_of_injOn hinj
  have h0 : (0 : ℚ) ∉ S := by
    intro h
    obtain ⟨ξ, hξ, hr0⟩ := Finset.mem_image.mp h
    apply (hrG ξ hξ).1
    rw [hr0]; simp
  have hST : (S : Set ℚ) ⊆ {r : ℚ | IsTame p i r ∧ ratHeight r ≤ (p : ℝ) ^ B} := by
    intro x hx
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨(hrG ξ hξ).1, (hrG ξ hξ).2, ξ, (Finset.mem_filter.mp hξ).2.1, hrR ξ hξ⟩, hrH ξ hξ⟩
  have hSr : mulRank (S : Set ℚ) ≤ 2 :=
    (TailAux.mulRank_mono hST ((TailAux.finite_height_le _).subset fun x hx => hx.2)).trans hr
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hL : 0 ≤ B * Real.log p := mul_nonneg hB.le (Real.log_nonneg hp1)
  have hpack := hChp ℚ (by simp) S h0 hSr (B * Real.log p) hL (fun x hx => by
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hx
    rw [TailAux.absLogHeight_rat]
    calc Real.log (ratHeight (r ξ)) ≤ Real.log ((p : ℝ) ^ B) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (RankAux.one_le_ratHeight _)) (hrH ξ hξ)
      _ = B * Real.log p := by rw [Real.log_rpow (by linarith)])
  rwa [hcard] at hpack

/-- the tuples `Δ⁴` -/
noncomputable def T4 : Finset (Fin 4 → (ZMod (p ^ j))ˣ) := Fintype.piFinset (fun _ => Ds p j)

lemma sum_T4 {γ : Type*} [AddCommMonoid γ] (f : (Fin 4 → (ZMod (p ^ j))ˣ) → γ) :
    ∑ η ∈ T4 p j, f η = ∑ a ∈ Ds p j, ∑ b ∈ Ds p j, ∑ c ∈ Ds p j, ∑ d ∈ Ds p j, f ![a, b, c, d] := by
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun η => (((η 0, η 1), η 2), η 3)) (fun x => ![x.1.1.1, x.1.1.2, x.1.2, x.2])
    ?_ ?_ ?_ ?_ ?_
  · intro η hη
    have h := Fintype.mem_piFinset.mp hη
    simp only [Finset.mem_product]
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
  · intro x hx
    simp only [Finset.mem_product] at hx
    refine Fintype.mem_piFinset.mpr fun k => ?_
    fin_cases k
    · exact hx.1.1.1
    · exact hx.1.1.2
    · exact hx.1.2
    · exact hx.2
  · intro η _
    funext k; fin_cases k <;> rfl
  · intro x _; rfl
  · intro η _
    congr 1
    funext k; fin_cases k <;> rfl

lemma sum_T4_perm {γ : Type*} [AddCommMonoid γ] (σ : Equiv.Perm (Fin 4))
    (f : (Fin 4 → (ZMod (p ^ j))ˣ) → γ) :
    ∑ η ∈ T4 p j, f (η ∘ σ) = ∑ η ∈ T4 p j, f η := by
  refine Finset.sum_nbij' (fun η => η ∘ σ) (fun η => η ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro η hη
    exact Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hη (σ k)
  · intro η hη
    exact Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hη (σ.symm k)
  · intro η _; funext k; simp
  · intro η _; funext k; simp
  · intro η _; rfl

lemma tt_perm {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (β : ℝ) (σ : Equiv.Perm (Fin 4))
    (η : Fin 4 → (ZMod (p ^ j))ˣ) : tt F w p j β (η ∘ σ) = tt F w p j β η := by
  unfold tt
  have h : ∀ a, ∏ k, Fe F w p j β ((η ∘ σ) k) a = ∏ k, Fe F w p j β (η k) a := fun a =>
    Equiv.prod_comp σ (fun k => Fe F w p j β (η k) a)
  simp_rw [h]

lemma card_Ds (hj : 1 ≤ j) : ((Ds p j).card : ℝ) = (p : ℝ) - 1 := by
  have h := FourierAux.card_Delta_finset (p := p) j hj
  have : (((Ds p j).card : ℝ) : ℂ) = (((p : ℝ) - 1 : ℝ) : ℂ) := by
    push_cast; exact h
  exact_mod_cast this

lemma sum_Cl_le (hj : 2 ≤ j) (a : (ZMod (p ^ j))ˣ) (ha : a ∈ Ds p j) :
    (∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0) ≤ 2 * (RB p j B).card := by
  rw [Finset.sum_boole]
  have := card_Cl_le p j B hj a (by simpa [Ds] using ha)
  exact_mod_cast this

lemma sum_Cl_le' (hj : 2 ≤ j) :
    (∑ a ∈ Ds p j, ∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0) ≤
      ((p : ℝ) - 1) * (2 * (RB p j B).card) := by
  calc (∑ a ∈ Ds p j, ∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0)
      ≤ ∑ _a ∈ Ds p j, (2 * ((RB p j B).card : ℝ)) :=
        Finset.sum_le_sum fun a ha => sum_Cl_le p j B hj a ha
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_Ds p j (by omega)]

lemma card_filter_T4 (P : (Fin 4 → (ZMod (p ^ j))ˣ) → Prop) [DecidablePred P] :
    (((T4 p j).filter P).card : ℝ) = ∑ η ∈ T4 p j, if P η then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]

lemma count_pd (hj : 2 ≤ j) :
    (((T4 p j).filter (fun η => Cl p j B (η 0) (η 1) ∧ Cl p j B (η 2) (η 3))).card : ℝ) ≤
      ((p : ℝ) - 1) ^ 2 * (2 * (RB p j B).card) ^ 2 := by
  rw [card_filter_T4, sum_T4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have e : ∀ a b c d : (ZMod (p ^ j))ˣ, (if Cl p j B a b ∧ Cl p j B c d then (1 : ℝ) else 0) =
      (if Cl p j B a b then (1 : ℝ) else 0) * (if Cl p j B c d then (1 : ℝ) else 0) := by
    intro a b c d; split_ifs <;> simp_all
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul]
  have h := sum_Cl_le' p j B hj
  have h0 : 0 ≤ ∑ a ∈ Ds p j, ∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc _ ≤ (((p : ℝ) - 1) * (2 * (RB p j B).card)) * (((p : ℝ) - 1) * (2 * (RB p j B).card)) :=
        mul_le_mul h h h0 (le_trans h0 h)
    _ = _ := by ring

lemma count_ps (hj : 2 ≤ j) :
    (((T4 p j).filter (fun η => Cl p j B (η 0) (η 1) ∧ Cl p j B (η 0) (η 2))).card : ℝ) ≤
      ((p : ℝ) - 1) ^ 2 * (2 * (RB p j B).card) ^ 2 := by
  rw [card_filter_T4, sum_T4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have e : ∀ a b c : (ZMod (p ^ j))ˣ, (if Cl p j B a b ∧ Cl p j B a c then (1 : ℝ) else 0) =
      (if Cl p j B a b then (1 : ℝ) else 0) * (if Cl p j B a c then (1 : ℝ) else 0) := by
    intro a b c; split_ifs <;> simp_all
  simp_rw [e]
  have hR : (0 : ℝ) ≤ 2 * (RB p j B).card := by positivity
  calc (∑ a ∈ Ds p j, ∑ b ∈ Ds p j, ∑ c ∈ Ds p j, ∑ _d ∈ Ds p j,
        (if Cl p j B a b then (1 : ℝ) else 0) * (if Cl p j B a c then (1 : ℝ) else 0))
      = ∑ a ∈ Ds p j, ((∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0) *
          (∑ c ∈ Ds p j, if Cl p j B a c then (1 : ℝ) else 0)) * ((p : ℝ) - 1) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, card_Ds p j (by omega)]; ring
    _ ≤ ∑ _a ∈ Ds p j, ((2 * ((RB p j B).card : ℝ)) * (2 * (RB p j B).card)) * ((p : ℝ) - 1) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have h1 := sum_Cl_le p j B hj a ha
        have h0 : 0 ≤ ∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
          have := (Fact.out : p.Prime).one_lt; have : (1 : ℝ) < p := by exact_mod_cast this
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h1 h0 hR) hp1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_Ds p j (by omega)]; ring

set_option maxSynthPendingDepth 3 in
lemma exists_perm : ∀ a b c d : Fin 4, a < b → c < d → (a ≠ c ∨ b ≠ d) →
    ∃ σ : Equiv.Perm (Fin 4), ((σ 0 = a ∧ σ 1 = b) ∨ (σ 0 = b ∧ σ 1 = a)) ∧
      (((σ 2 = c ∧ σ 3 = d) ∨ (σ 2 = d ∧ σ 3 = c)) ∨
        ((σ 0 = c ∧ σ 2 = d) ∨ (σ 0 = d ∧ σ 2 = c))) := by
  decide

/-- two distinct close-pair conditions: at most `(p-1)² (2|RB|)²` tuples -/
lemma count_two (hj : 2 ≤ j) (a b c d : Fin 4) (hab : a < b) (hcd : c < d) (hne : a ≠ c ∨ b ≠ d) :
    (((T4 p j).filter (fun η => Cl p j B (η a) (η b) ∧ Cl p j B (η c) (η d))).card : ℝ) ≤
      ((p : ℝ) - 1) ^ 2 * (2 * (RB p j B).card) ^ 2 := by
  obtain ⟨σ, h1, h2⟩ := exists_perm a b c d hab hcd hne
  have hc : ∀ x y : (ZMod (p ^ j))ˣ, Cl p j B x y ↔ Cl p j B y x := fun x y => Cl_comm p j B
  rw [card_filter_T4]
  rcases h2 with h2 | h2
  · have hiff : ∀ η : Fin 4 → (ZMod (p ^ j))ˣ, (Cl p j B (η a) (η b) ∧ Cl p j B (η c) (η d)) ↔
        (Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 1) ∧ Cl p j B ((η ∘ σ) 2) ((η ∘ σ) 3)) := by
      intro η
      simp only [Function.comp_apply]
      rcases h1 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rcases h2 with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
        simp only [e0, e1, e2, e3] <;>
        exact and_congr (by first | exact Iff.rfl | exact hc _ _) (by first | exact Iff.rfl | exact hc _ _)
    calc (∑ η ∈ T4 p j, if Cl p j B (η a) (η b) ∧ Cl p j B (η c) (η d) then (1 : ℝ) else 0)
        = ∑ η ∈ T4 p j, (if Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 1) ∧ Cl p j B ((η ∘ σ) 2) ((η ∘ σ) 3)
            then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun η _ => by simp only [hiff η]
      _ = _ := sum_T4_perm p j σ (fun ζ : Fin 4 → (ZMod (p ^ j))ˣ =>
            if Cl p j B (ζ 0) (ζ 1) ∧ Cl p j B (ζ 2) (ζ 3) then (1 : ℝ) else 0)
      _ = _ := (card_filter_T4 p j _).symm
      _ ≤ _ := count_pd p j B hj
  · have hiff : ∀ η : Fin 4 → (ZMod (p ^ j))ˣ, (Cl p j B (η a) (η b) ∧ Cl p j B (η c) (η d)) ↔
        (Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 1) ∧ Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 2)) := by
      intro η
      simp only [Function.comp_apply]
      rcases h1 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rcases h2 with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
        simp only [e0, e1, e2, e3] at * <;>
        first
        | exact and_congr (by first | exact Iff.rfl | exact hc _ _) (by first | exact Iff.rfl | exact hc _ _)
        | (subst_vars; exact and_congr (by first | exact Iff.rfl | exact hc _ _)
            (by first | exact Iff.rfl | exact hc _ _))
    calc (∑ η ∈ T4 p j, if Cl p j B (η a) (η b) ∧ Cl p j B (η c) (η d) then (1 : ℝ) else 0)
        = ∑ η ∈ T4 p j, (if Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 1) ∧ Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 2)
            then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun η _ => by simp only [hiff η]
      _ = _ := sum_T4_perm p j σ (fun ζ : Fin 4 → (ZMod (p ^ j))ˣ =>
            if Cl p j B (ζ 0) (ζ 1) ∧ Cl p j B (ζ 0) (ζ 2) then (1 : ℝ) else 0)
      _ = _ := (card_filter_T4 p j _).symm
      _ ≤ _ := count_ps p j B hj

lemma exists_perm01 : ∀ a b : Fin 4, a < b → ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b := by
  decide

variable {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (β : ℝ)

/-- by symmetry every pair of positions gives the same close-pair sum -/
lemma sum_pair_eq (a b : Fin 4) (hab : a < b) :
    ∑ η ∈ T4 p j, (if Cl p j B (η a) (η b) then tt F w p j β η else 0) =
      ∑ η ∈ T4 p j, (if Cl p j B (η 0) (η 1) then tt F w p j β η else 0) := by
  obtain ⟨σ, e0, e1⟩ := exists_perm01 a b hab
  calc ∑ η ∈ T4 p j, (if Cl p j B (η a) (η b) then tt F w p j β η else 0)
      = ∑ η ∈ T4 p j, (if Cl p j B ((η ∘ σ) 0) ((η ∘ σ) 1) then tt F w p j β (η ∘ σ) else 0) := by
        refine Finset.sum_congr rfl fun η _ => ?_
        simp only [Function.comp_apply, e0, e1, tt_perm]
    _ = _ := sum_T4_perm p j σ (fun ζ => if Cl p j B (ζ 0) (ζ 1) then tt F w p j β ζ else 0)

/-- the close pairs of entries -/
noncomputable def CPs : Finset ((ZMod (p ^ j))ˣ × (ZMod (p ^ j))ˣ) :=
  (Ds p j ×ˢ Ds p j).filter (fun ab => Cl p j B ab.1 ab.2)

/-- `G(x) = Σ_{close (a,b)} F_a(x) F_b(x)` -/
noncomputable def Gc (x : ZMod (p ^ j)) : ℂ :=
  ∑ ab ∈ CPs p j B, Fe F w p j β ab.1 x * Fe F w p j β ab.2 x

/-- **(B-Γ)** the close-pair sum is `q⁻¹ Σ_x G(x) S(x)²` -/
lemma sum_pair01 :
    ∑ η ∈ T4 p j, (if Cl p j B (η 0) (η 1) then tt F w p j β η else 0) =
      (∑ x : ZMod (p ^ j), Gc p j B F w β x * (∑ c ∈ Ds p j, Fe F w p j β c x) ^ 2) /
        (p ^ j : ℂ) := by
  have h1 : ∀ η : Fin 4 → (ZMod (p ^ j))ˣ, (if Cl p j B (η 0) (η 1) then tt F w p j β η else 0) =
      (∑ x : ZMod (p ^ j), if Cl p j B (η 0) (η 1) then ∏ k, Fe F w p j β (η k) x else 0) /
        (p ^ j : ℂ) := by
    intro η; unfold tt; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_T4]
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hG : Gc p j B F w β x = ∑ a ∈ Ds p j, ∑ b ∈ Ds p j,
      if Cl p j B a b then Fe F w p j β a x * Fe F w p j β b x else 0 := by
    unfold Gc CPs; rw [Finset.sum_filter, Finset.sum_product]
  rw [hG, sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  · simp

lemma card_CPs_le (hj : 2 ≤ j) : ((CPs p j B).card : ℝ) ≤ ((p : ℝ) - 1) * (2 * (RB p j B).card) := by
  have h := sum_Cl_le' p j B hj
  have e : ((CPs p j B).card : ℝ) =
      ∑ a ∈ Ds p j, ∑ b ∈ Ds p j, if Cl p j B a b then (1 : ℝ) else 0 := by
    unfold CPs
    rw [Finset.card_filter]; push_cast
    rw [Finset.sum_product]
  rw [e]; exact h

/-- **(B-G)** `q⁻¹ Σ_x |G(x)|² ≤ |CP|² K` -/
lemma sum_normsq_Gc_le (K : ℝ)
    (hKF : ∀ η ∈ Ds p j, (∑ x : ZMod (p ^ j), ‖Fe F w p j β η x‖ ^ 4) / (p ^ j : ℝ) ≤ K) :
    (∑ x : ZMod (p ^ j), ‖Gc p j B F w β x‖ ^ 2) / (p ^ j : ℝ) ≤ ((CPs p j B).card : ℝ) ^ 2 * K := by
  have hq : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) j
  set N := ((CPs p j B).card : ℝ)
  have hpt : ∀ x, ‖Gc p j B F w β x‖ ^ 2 ≤ N * ∑ ab ∈ CPs p j B,
      (‖Fe F w p j β ab.1 x‖ ^ 4 + ‖Fe F w p j β ab.2 x‖ ^ 4) / 2 := by
    intro x
    have h1 : ‖Gc p j B F w β x‖ ≤ ∑ ab ∈ CPs p j B, ‖Fe F w p j β ab.1 x‖ * ‖Fe F w p j β ab.2 x‖ := by
      unfold Gc; refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp_rw [norm_mul]
    have h2 := sq_sum_le_card_mul_sum_sq (s := CPs p j B)
      (f := fun ab => ‖Fe F w p j β ab.1 x‖ * ‖Fe F w p j β ab.2 x‖)
    calc ‖Gc p j B F w β x‖ ^ 2
        ≤ (∑ ab ∈ CPs p j B, ‖Fe F w p j β ab.1 x‖ * ‖Fe F w p j β ab.2 x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ N * ∑ ab ∈ CPs p j B, (‖Fe F w p j β ab.1 x‖ * ‖Fe F w p j β ab.2 x‖) ^ 2 := h2
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ab _ => ?_) (by positivity)
          nlinarith [sq_nonneg (‖Fe F w p j β ab.1 x‖ ^ 2 - ‖Fe F w p j β ab.2 x‖ ^ 2)]
  have hK0 : ∀ ab ∈ CPs p j B, ((∑ x : ZMod (p ^ j), ‖Fe F w p j β ab.1 x‖ ^ 4) / (p ^ j : ℝ) +
      (∑ x : ZMod (p ^ j), ‖Fe F w p j β ab.2 x‖ ^ 4) / (p ^ j : ℝ)) / 2 ≤ K := by
    intro ab hab
    have hm := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1)
    have := hKF ab.1 hm.1
    have := hKF ab.2 hm.2
    linarith
  calc (∑ x : ZMod (p ^ j), ‖Gc p j B F w β x‖ ^ 2) / (p ^ j : ℝ)
      ≤ (∑ x : ZMod (p ^ j), N * ∑ ab ∈ CPs p j B,
          (‖Fe F w p j β ab.1 x‖ ^ 4 + ‖Fe F w p j β ab.2 x‖ ^ 4) / 2) / (p ^ j : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) hq.le
    _ = N * ∑ ab ∈ CPs p j B, ((∑ x : ZMod (p ^ j), ‖Fe F w p j β ab.1 x‖ ^ 4) / (p ^ j : ℝ) +
          (∑ x : ZMod (p ^ j), ‖Fe F w p j β ab.2 x‖ ^ 4) / (p ^ j : ℝ)) / 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        field_simp
    _ ≤ N * ∑ _ab ∈ CPs p j B, K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hK0) (by positivity)
    _ = N ^ 2 * K := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **(B-Γ bound)** -/
lemma norm_Gamma_le (K : ℝ)
    (hKF : ∀ η ∈ Ds p j, (∑ x : ZMod (p ^ j), ‖Fe F w p j β η x‖ ^ 4) / (p ^ j : ℝ) ≤ K) :
    ‖(∑ x : ZMod (p ^ j), Gc p j B F w β x * (∑ c ∈ Ds p j, Fe F w p j β c x) ^ 2) / (p ^ j : ℂ)‖ ≤
      6 * (((CPs p j B).card : ℝ) ^ 2 * K) +
        (∑ x : ZMod (p ^ j), ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 4) / (p ^ j : ℝ) / 24 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) j
  have hG := sum_normsq_Gc_le p j B F w β K hKF
  rw [norm_div, show ‖((p : ℂ) ^ j)‖ = (p : ℝ) ^ j by rw [norm_pow, Complex.norm_natCast]]
  have hpt : ∀ x : ZMod (p ^ j), ‖Gc p j B F w β x * (∑ c ∈ Ds p j, Fe F w p j β c x) ^ 2‖ ≤
      6 * ‖Gc p j B F w β x‖ ^ 2 + ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 4 / 24 := by
    intro x
    rw [norm_mul, norm_pow]
    nlinarith [sq_nonneg (‖Gc p j B F w β x‖ - ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 2 / 12)]
  calc ‖∑ x : ZMod (p ^ j), Gc p j B F w β x * (∑ c ∈ Ds p j, Fe F w p j β c x) ^ 2‖ /
        (p : ℝ) ^ j
      ≤ (∑ x : ZMod (p ^ j), (6 * ‖Gc p j B F w β x‖ ^ 2 +
          ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 4 / 24)) / (p : ℝ) ^ j :=
        div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hpt x))
          hq.le
    _ = 6 * ((∑ x : ZMod (p ^ j), ‖Gc p j B F w β x‖ ^ 2) / (p : ℝ) ^ j) +
          (∑ x : ZMod (p ^ j), ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 4) / (p : ℝ) ^ j / 24 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]; ring
    _ ≤ _ := by gcongr

/-- the six pairs of positions -/
def PR : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun k => k.1 < k.2)

lemma card_PR : PR.card = 6 := by decide
lemma card_offDiag_PR : PR.offDiag.card = 30 := by decide

/-- no two entries of the tuple are close -/
def NC (η : Fin 4 → (ZMod (p ^ j))ˣ) : Prop := ∀ k ∈ PR, ¬ Cl p j B (η k.1) (η k.2)

/-- the number of close pairs of entries -/
noncomputable def mult (η : Fin 4 → (ZMod (p ^ j))ˣ) : ℕ :=
  (PR.filter (fun k => Cl p j B (η k.1) (η k.2))).card

/-- **(B)** reduction to tuples without close pairs:
`J ≤ (4/3)|Σ_{NC} t| + 352 (p-1)² |RB|² K` -/
lemma reduce_NC (hj : 2 ≤ j) (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ η ∈ T4 p j, ‖tt F w p j β η‖ ≤ K)
    (hKF : ∀ η ∈ Ds p j, (∑ x : ZMod (p ^ j), ‖Fe F w p j β η x‖ ^ 4) / (p ^ j : ℝ) ≤ K)
    (J : ℝ) (hJ : (J : ℂ) = ∑ η ∈ T4 p j, tt F w p j β η)
    (hJS : (∑ x : ZMod (p ^ j), ‖∑ c ∈ Ds p j, Fe F w p j β c x‖ ^ 4) / (p ^ j : ℝ) = J) :
    J ≤ 4 / 3 * ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η‖ +
      352 * ((p : ℝ) - 1) ^ 2 * ((RB p j B).card : ℝ) ^ 2 * K := by
  set Γ0 := ∑ η ∈ T4 p j, (if Cl p j B (η 0) (η 1) then tt F w p j β η else 0)
  set R := ((RB p j B).card : ℝ)
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    linarith
  -- (1)–(2): `Σ_η m(η) t(η) = 6 Γ0`
  have hm : ∀ η : Fin 4 → (ZMod (p ^ j))ˣ, (mult p j B η : ℂ) * tt F w p j β η =
      ∑ k ∈ PR, (if Cl p j B (η k.1) (η k.2) then tt F w p j β η else 0) := by
    intro η
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  have hsum6 : ∑ η ∈ T4 p j, (mult p j B η : ℂ) * tt F w p j β η = 6 * Γ0 := by
    simp_rw [hm]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => Γ0) fun (k : Fin 4 × Fin 4) hk =>
      sum_pair_eq p j B F w β k.1 k.2 (by simpa [PR] using hk)]
    rw [Finset.sum_const, card_PR]; simp
  -- (3): the remainder term
  set E : (Fin 4 → (ZMod (p ^ j))ˣ) → ℂ := fun η =>
    ((mult p j B η : ℂ) - (if 1 ≤ mult p j B η then 1 else 0)) * tt F w p j β η
  have hsplit : ∑ η ∈ T4 p j, tt F w p j β η =
      ∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η + (6 * Γ0 - ∑ η ∈ T4 p j, E η) := by
    rw [← Finset.sum_filter_add_sum_filter_not (T4 p j) (NC p j B), ← hsum6,
      ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hiff : ¬ NC p j B η ↔ 1 ≤ mult p j B η := by
      unfold NC mult
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [E]
    by_cases h : NC p j B η
    · have : ¬ 1 ≤ mult p j B η := fun h' => (hiff.mpr h') h
      simp [h, this]
    · have : 1 ≤ mult p j B η := hiff.mp h
      simp [h, this]
      ring
  -- (4): the remainder is bounded by the number of pairs of close pairs
  have hpt : ∀ η ∈ T4 p j, ‖E η‖ ≤ (((mult p j B η : ℝ)) ^ 2 - mult p j B η) * K := by
    intro η hη
    simp only [E]
    rw [norm_mul]
    set m := mult p j B η
    have hnorm : ‖(m : ℂ) - (if 1 ≤ m then 1 else 0)‖ ≤ (m : ℝ) ^ 2 - m := by
      by_cases hm : 1 ≤ m
      · rw [if_pos hm, (show ((m : ℂ) - 1) = (((m : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring),
          Complex.norm_real, Real.norm_eq_abs]
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        rw [abs_of_nonneg (by linarith)]
        nlinarith
      · rw [if_neg hm]
        have : m = 0 := by omega
        simp [this]
    exact mul_le_mul hnorm (hK η hη) (norm_nonneg _) (le_trans (norm_nonneg _) hnorm)
  -- (5): `Σ_η (m² - m) = Σ_{k ≠ k'} #{both close}`
  have hoff : ∀ η : Fin 4 → (ZMod (p ^ j))ˣ, ((mult p j B η : ℝ)) ^ 2 - mult p j B η =
      ∑ kk ∈ PR.offDiag, (if Cl p j B (η kk.1.1) (η kk.1.2) ∧ Cl p j B (η kk.2.1) (η kk.2.2)
        then (1 : ℝ) else 0) := by
    intro η
    rw [Finset.sum_boole]
    have e : PR.offDiag.filter (fun kk : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
        Cl p j B (η kk.1.1) (η kk.1.2) ∧ Cl p j B (η kk.2.1) (η kk.2.2)) =
        (PR.filter (fun k => Cl p j B (η k.1) (η k.2))).offDiag := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      tauto
    rw [e, Finset.offDiag_card]
    unfold mult
    set c := (PR.filter (fun k => Cl p j B (η k.1) (η k.2))).card
    rw [Nat.cast_sub (Nat.le_mul_self c)]; push_cast; ring
  have hcount : ∑ η ∈ T4 p j, (((mult p j B η : ℝ)) ^ 2 - mult p j B η) ≤
      30 * (((p : ℝ) - 1) ^ 2 * (2 * R) ^ 2) := by
    simp_rw [hoff]
    rw [Finset.sum_comm]
    calc ∑ kk ∈ PR.offDiag, ∑ η ∈ T4 p j, (if Cl p j B (η kk.1.1) (η kk.1.2) ∧
          Cl p j B (η kk.2.1) (η kk.2.2) then (1 : ℝ) else 0)
        ≤ ∑ _kk ∈ PR.offDiag, (((p : ℝ) - 1) ^ 2 * (2 * R) ^ 2) := by
          refine Finset.sum_le_sum fun kk hkk => ?_
          obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hkk
          have h1' : kk.1.1 < kk.1.2 := by simpa [PR] using h1
          have h2' : kk.2.1 < kk.2.2 := by simpa [PR] using h2
          have hne : kk.1.1 ≠ kk.2.1 ∨ kk.1.2 ≠ kk.2.2 := by
            by_contra hc
            push Not at hc
            exact h3 (Prod.ext hc.1 hc.2)
          rw [← card_filter_T4]
          exact count_two p j B hj _ _ _ _ h1' h2' hne
      _ = _ := by rw [Finset.sum_const, card_offDiag_PR]; simp
  have hE : ‖∑ η ∈ T4 p j, E η‖ ≤ 30 * (((p : ℝ) - 1) ^ 2 * (2 * R) ^ 2) * K := by
    calc ‖∑ η ∈ T4 p j, E η‖ ≤ ∑ η ∈ T4 p j, ‖E η‖ := norm_sum_le _ _
      _ ≤ ∑ η ∈ T4 p j, (((mult p j B η : ℝ)) ^ 2 - mult p j B η) * K :=
          Finset.sum_le_sum hpt
      _ = (∑ η ∈ T4 p j, (((mult p j B η : ℝ)) ^ 2 - mult p j B η)) * K := by
          rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount hK0
  -- (6): combine
  have hJ0 : 0 ≤ J := by
    rw [← hJS]; positivity
  have hΓ : ‖Γ0‖ ≤ 6 * (((CPs p j B).card : ℝ) ^ 2 * K) + J / 24 := by
    have := norm_Gamma_le p j B F w β K hKF
    rw [← sum_pair01, hJS] at this
    exact this
  have hCP := card_CPs_le p j B hj
  have hCP2 : ((CPs p j B).card : ℝ) ^ 2 * K ≤ 4 * (((p : ℝ) - 1) ^ 2 * R ^ 2 * K) := by
    have h0 : (0 : ℝ) ≤ (CPs p j B).card := by positivity
    have : ((CPs p j B).card : ℝ) ^ 2 ≤ (((p : ℝ) - 1) * (2 * R)) ^ 2 :=
      pow_le_pow_left₀ h0 hCP 2
    nlinarith
  have hmain : J ≤ ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η‖ + 6 * ‖Γ0‖ +
      ‖∑ η ∈ T4 p j, E η‖ := by
    have h := congrArg norm hJ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ0, hsplit] at h
    rw [h]
    calc ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η + (6 * Γ0 - ∑ η ∈ T4 p j, E η)‖
        ≤ ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η‖ + ‖6 * Γ0 - ∑ η ∈ T4 p j, E η‖ :=
          norm_add_le _ _
      _ ≤ ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η‖ + (‖6 * Γ0‖ + ‖∑ η ∈ T4 p j, E η‖) :=
          by gcongr; exact norm_sub_le _ _
      _ = _ := by rw [norm_mul]; norm_num; ring
  have hE' : ‖∑ η ∈ T4 p j, E η‖ ≤ 120 * (((p : ℝ) - 1) ^ 2 * R ^ 2 * K) := by
    calc _ ≤ 30 * (((p : ℝ) - 1) ^ 2 * (2 * R) ^ 2) * K := hE
      _ = _ := by ring
  have hX : 0 ≤ ((p : ℝ) - 1) ^ 2 * R ^ 2 * K := by positivity
  nlinarith

end Up4B

namespace Up4C
open Up4A Up4B

variable (p j : ℕ) [hpf : Fact p.Prime]

/-- **ratio_rep**: if `b u ≡ c v (mod p^j)` with `0 < |b|, |c| ≤ H < p^{j - ⌊j/2⌋}`, then
`u/v` has a representative of height `≤ H` modulo `Q = p^{⌊j/2⌋}` (cancel the common power
of `p`). -/
lemma ratio_rep (u v : (ZMod (p ^ j))ˣ) (b c : ℤ) (hb : b ≠ 0) (hc : c ≠ 0) (H : ℝ)
    (hbH : (|b| : ℝ) ≤ H) (hcH : (|c| : ℝ) ≤ H) (hHj : H < (p : ℝ) ^ (j - j / 2))
    (h : (b : ZMod (p ^ j)) * u = (c : ZMod (p ^ j)) * v) :
    HasRepOfHeight p (j / 2) (red p j (u * v⁻¹)) H := by
  have hp := (Fact.out : p.Prime)
  set ρ := u * v⁻¹
  have hρ : (b : ZMod (p ^ j)) * ρ = c := by
    simp only [ρ, Units.val_mul]
    rw [← mul_assoc, h, mul_assoc, Units.mul_inv, mul_one]
  -- an integer lift `e` of `ρ`, prime to `p`
  set e : ℕ := (ρ : ZMod (p ^ j)).val
  have hej : j ≠ 0 := by
    rintro rfl
    simp at hHj
    linarith [abs_pos.mpr hb, (show (1 : ℝ) ≤ |(b : ℝ)| by exact_mod_cast Int.one_le_abs hb)]
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have he : ((e : ℤ) : ZMod (p ^ j)) = ρ := by simp [e]
  have hecop : ¬ (p : ℤ) ∣ e := by
    intro hd
    have hu := ρ.isUnit
    rw [← he] at hu
    obtain ⟨t, ht⟩ := hd
    rw [ht] at hu
    push_cast at hu
    have : IsUnit ((p : ZMod (p ^ j))) := isUnit_of_mul_isUnit_left hu
    rw [ZMod.isUnit_iff_coprime] at this
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this (dvd_pow_self p hej))
  have hdiv : ((p ^ j : ℕ) : ℤ) ∣ b * e - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show ((e : ℕ) : ZMod (p ^ j)) = ρ from ZMod.natCast_zmod_val _, hρ, sub_self]
  -- the `p`-part of `b`
  obtain ⟨k, b'', hb'', hbk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hb) p
    hp.one_lt.ne'
  have hb''0 : b'' ≠ 0 := by rintro rfl; simp at hbk; exact hb hbk
  have hpk : ((p : ℝ) ^ k) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, hbk]; push_cast
    have : (1 : ℝ) ≤ b'' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb''0
    nlinarith [pow_pos (show (0 : ℝ) < p by exact_mod_cast hp.pos) k]
  have hkj : k < j - j / 2 := by
    by_contra hk
    push Not at hk
    have : (p : ℝ) ^ (j - j / 2) ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hk
    linarith
  have hpkb : ((p : ℤ) ^ k) ∣ b := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, hbk]
    exact dvd_mul_right _ _
  obtain ⟨b', rfl⟩ := hpkb
  have hb' : ¬ (p : ℤ) ∣ b' := by
    intro hd
    apply hb''
    have h1 : b'.natAbs = b'' := by
      have := hbk
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) this
    rw [← h1]; exact Int.natAbs_dvd_natAbs.mpr hd |>.trans (by simp)
  have hqk : ((p : ℤ) ^ k) ∣ ((p ^ j : ℕ) : ℤ) := by
    push_cast; exact pow_dvd_pow _ (by omega)
  have hpkc : ((p : ℤ) ^ k) ∣ c := by
    have h1 : ((p : ℤ) ^ k) ∣ (p : ℤ) ^ k * b' * e := by
      rw [mul_assoc]; exact dvd_mul_right _ _
    have := dvd_sub h1 (hqk.trans hdiv)
    simpa using this
  obtain ⟨c', rfl⟩ := hpkc
  have hpk0 : ((p : ℤ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  obtain ⟨t, ht⟩ := hdiv
  have hq : ((p ^ j : ℕ) : ℤ) = (p : ℤ) ^ k * (p : ℤ) ^ (j - k) := by
    push_cast; rw [← pow_add]; congr 1; omega
  have ht' : b' * e - c' = (p : ℤ) ^ (j - k) * t := by
    have : (p : ℤ) ^ k * (b' * e - c') = (p : ℤ) ^ k * ((p : ℤ) ^ (j - k) * t) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← hq]; linear_combination ht
    exact mul_left_cancel₀ hpk0 this
  have hc' : ¬ (p : ℤ) ∣ c' := by
    intro hd
    have h1 : (p : ℤ) ∣ (p : ℤ) ^ (j - k) * t := dvd_mul_of_dvd_left
      (dvd_pow_self _ (by omega)) _
    have h2 : (p : ℤ) ∣ b' * e := by
      have := dvd_add h1 hd
      rwa [← ht', sub_add_cancel] at this
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd h2 with h3 | h3
    · exact hb' h3
    · exact hecop h3
  -- the congruence modulo `Q`
  have hQ : ((p : ℤ) ^ (j / 2)) ∣ b' * e - c' := by
    rw [ht']; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hredρ : ((e : ℕ) : ZMod (p ^ (j / 2))) = (red p j ρ : ZMod (p ^ (j / 2))) := by
    simp only [red, ZMod.unitsMap, Units.coe_map, MonoidHom.coe_coe, ZMod.castHom_apply]
    rw [← ZMod.natCast_zmod_val (ρ : ZMod (p ^ j)), ZMod.cast_natCast (pow_dvd_pow p (Nat.div_le_self j 2))]
  have hcongQ : ((b' : ZMod (p ^ (j / 2)))) * (red p j ρ : ZMod (p ^ (j / 2))) = c' := by
    rw [← hredρ]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (b' * e - c') (p ^ (j / 2))).mpr (by exact_mod_cast hQ)
    push_cast at this
    exact sub_eq_zero.mp this
  -- the representative `c'/b'`
  have hb'0 : b' ≠ 0 := by rintro rfl; exact hb (by simp)
  set r : ℚ := Rat.divInt c' b'
  have hnum : r.num ∣ c' := Rat.num_dvd c' hb'0
  have hden : (r.den : ℤ) ∣ b' := Rat.den_dvd c' b'
  have hcross : r.num * b' = c' * r.den := by
    have h1 : (r.num : ℚ) / r.den = (c' : ℚ) / b' := by
      rw [Rat.num_div_den]; simp [r, Rat.divInt_eq_div]
    have hd0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hb0 : (b' : ℚ) ≠ 0 := by exact_mod_cast hb'0
    rw [div_eq_div_iff hd0 hb0] at h1
    exact_mod_cast h1
  have habs_b : (|b'| : ℝ) ≤ H := by
    refine le_trans ?_ hbH
    push_cast; rw [abs_mul]
    have : (1 : ℝ) ≤ |(p : ℝ) ^ k| := by
      rw [abs_of_pos (pow_pos (by exact_mod_cast hp.pos) k)]
      exact one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    nlinarith [abs_nonneg (b' : ℝ)]
  have habs_c : (|c'| : ℝ) ≤ H := by
    refine le_trans ?_ hcH
    push_cast; rw [abs_mul]
    have : (1 : ℝ) ≤ |(p : ℝ) ^ k| := by
      rw [abs_of_pos (pow_pos (by exact_mod_cast hp.pos) k)]
      exact one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    nlinarith [abs_nonneg (c' : ℝ)]
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · unfold ratHeight
    refine max_le ?_ ?_
    · have h1 : |r.num| ≤ |c'| := Int.le_of_dvd (abs_pos.mpr (by rintro rfl; exact hc (by simp)))
        ((abs_dvd_abs _ _).mpr hnum)
      exact le_trans (by exact_mod_cast h1) habs_c
    · have h1 : (r.den : ℤ) ≤ |b'| := Int.le_of_dvd (abs_pos.mpr hb'0) ((dvd_abs _ _).mpr hden)
      exact le_trans (by exact_mod_cast h1) habs_b
  · exact fun hd => hc' (hd.trans hnum)
  · exact fun hd => hb' ((Int.natCast_dvd_natCast.mpr hd).trans hden)
  · -- `num ≡ ξ den` after cancelling `b'`
    have hnat : IsUnit ((b'.natAbs : ZMod (p ^ (j / 2)))) := by
      rw [ZMod.isUnit_iff_coprime]
      refine Nat.Coprime.pow_right _ ?_
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd; exact hb' (Int.natCast_dvd.mpr hd)
    have hbu : IsUnit ((b' : ZMod (p ^ (j / 2)))) := by
      rcases Int.natAbs_eq b' with h | h
      · rw [h, Int.cast_natCast]; exact hnat
      · rw [h, Int.cast_neg, Int.cast_natCast]; exact hnat.neg
    apply hbu.mul_right_cancel
    have := congrArg (fun z : ℤ => (z : ZMod (p ^ (j / 2)))) hcross
    push_cast at this
    rw [this, ← hcongQ]; ring

section Minors
variable {R : Type*} [CommRing R]

/-- the signed maximal minors of three rows in `R⁴` -/
def mv (x : Fin 3 → Fin 4 → R) (k : Fin 4) : R :=
  (-1) ^ (k : ℕ) * ((Matrix.of x).submatrix id k.succAbove).det

/-- **(M1)** expansion along the first row -/
lemma det_cons_eq (y : Fin 4 → R) (x : Fin 3 → Fin 4 → R) :
    (Matrix.of (Fin.cons y x : Fin 4 → Fin 4 → R)).det = ∑ k, y k * mv x k := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mv, Matrix.of_apply, Fin.cons_zero]
  have : (Matrix.of (Fin.cons y x : Fin 4 → Fin 4 → R)).submatrix Fin.succ k.succAbove =
      (Matrix.of x).submatrix id k.succAbove := by
    ext a b; simp
  rw [this]; ring

lemma mv_map {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 3 → Fin 4 → R) (k : Fin 4) :
    f (mv x k) = mv (fun i l => f (x i l)) k := by
  simp only [mv, map_mul, map_pow, map_neg, map_one]
  congr 1
  rw [RingHom.map_det]
  congr 1

/-- **(M5)** a square matrix killing a vector with a unit entry has determinant zero -/
lemma det_eq_zero_of_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i₀ : Fin n)
    (hv : IsUnit (v i₀)) (h : A.mulVec v = 0) : A.det = 0 := by
  have h1 : (A.adjugate * A).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have := congrFun h1 i₀
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact (hv.mul_left_eq_zero).mp this

/-- **(M4)** rows annihilated by `η` give `b_i η_l = b_l η_i` -/
lemma mv_cross (x : Fin 3 → Fin 4 → R) (η : Fin 4 → R) (hη : IsUnit (η 0))
    (hx : ∀ i, ∑ l, x i l * η l = 0) (i l : Fin 4) : mv x i * η l = mv x l * η i := by
  set y : Fin 4 → R := Pi.single i (η l) - Pi.single l (η i)
  have hA : (Matrix.of (Fin.cons y x : Fin 4 → Fin 4 → R)).mulVec η = 0 := by
    funext r
    refine Fin.cases ?_ (fun r' => ?_) r
    · simp only [Matrix.mulVec, Matrix.of_apply, Fin.cons_zero, dotProduct, Pi.zero_apply, y,
        Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      simp [Pi.single_apply, mul_comm]
    · simp only [Matrix.mulVec, Matrix.of_apply, Fin.cons_succ, dotProduct, Pi.zero_apply]
      exact hx r'
  have h0 := det_eq_zero_of_mulVec _ η 0 hη hA
  rw [det_cons_eq] at h0
  simp only [y, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h0
  simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h0
  linear_combination h0

end Minors

/-- **(M2)** `|b_k| ≤ 6A³` for entries bounded by `A` -/
lemma abs_mv_le (x : Fin 3 → Fin 4 → ℤ) (A : ℤ) (hA : ∀ i l, |x i l| ≤ A) (k : Fin 4) :
    |mv x k| ≤ 6 * A ^ 3 := by
  unfold mv
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  set N := (Matrix.of x).submatrix id k.succAbove
  have hN : ∀ i l, |N i l| ≤ A := fun i l => hA i (k.succAbove l)
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0 0)
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ • ∏ i, N (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin 3), |Equiv.Perm.sign σ • ∏ i, N (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 3), A ^ 3 := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have h1 : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [Int.cast_id, h1, one_mul, Finset.abs_prod]
        calc ∏ i, |N (σ i) i| ≤ ∏ _i : Fin 3, A :=
              Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hN _ _)
          _ = A ^ 3 := by simp
    _ = 6 * A ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        simp [Nat.factorial]

/-- **(M3)** three independent rows have a nonzero maximal minor -/
lemma exists_mv_ne_zero (x : Fin 3 → Fin 4 → ℤ)
    (hx : LinearIndependent ℚ (fun i => fun l => (x i l : ℚ))) : ∃ k, mv x k ≠ 0 := by
  set xq : Fin 3 → Fin 4 → ℚ := fun i => fun l => (x i l : ℚ)
  have hspan : Submodule.span ℚ (Set.range xq) ≠ ⊤ := by
    intro htop
    have h1 := finrank_range_le_card (R := ℚ) xq
    unfold Set.finrank at h1
    rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
    omega
  have hk : ∃ k : Fin 4, (Pi.single k 1 : Fin 4 → ℚ) ∉ Submodule.span ℚ (Set.range xq) := by
    by_contra hall
    push Not at hall
    apply hspan
    rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin 4)).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simpa using hall k
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, fun h0 => ?_⟩
  have hind : LinearIndependent ℚ (Fin.cons (Pi.single k 1) xq : Fin 4 → Fin 4 → ℚ) :=
    hx.finCons hk
  have hunit : IsUnit (Matrix.of (Fin.cons (Pi.single k 1) xq : Fin 4 → Fin 4 → ℚ)) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hind
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [det_cons_eq] at hdet
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hdet
  have : mv xq k = ((mv x k : ℤ) : ℚ) := (mv_map (Int.castRingHom ℚ) x k).symm
  rw [this, h0, Int.cast_zero] at hdet
  exact not_isUnit_zero hdet

/-- the solutions of `Σ η_k n_k ≡ 0 (q)` with `n ∈ idx⁴` -/
noncomputable def Sol (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset (fun _ => idx p (Zpar p β))).filter
    (fun n => ∑ k, (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j)) = 0)

/-- the rational vector of `n` -/
def toQ (n : Fin 4 → ℕ) : Fin 4 → ℚ := fun k => (n k : ℚ)

/-- three linearly independent solutions -/
def D3 (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) : Prop :=
  ∃ n₁ ∈ Sol p j β η, ∃ n₂ ∈ Sol p j β η, ∃ n₃ ∈ Sol p j β η,
    LinearIndependent ℚ ![toQ n₁, toQ n₂, toQ n₃]

lemma mem_Sol {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {n : Fin 4 → ℕ} :
    n ∈ Sol p j β η ↔ (∀ k, n k ∈ idx p (Zpar p β)) ∧
      ∑ k, (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j)) = 0 := by
  simp [Sol, Fintype.mem_piFinset]

lemma Sol_bound {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {n : Fin 4 → ℕ} (hn : n ∈ Sol p j β η)
    (k : Fin 4) : 1 ≤ n k ∧ n k ≤ ⌊Zpar p β⌋₊ := by
  have := ((mem_Sol p j).mp hn).1 k
  simp only [idx, Finset.mem_filter, Finset.mem_Icc] at this
  exact this.1

/-- the residues counted by `R₀` -/
noncomputable def R0set (β : ℝ) : Finset (ZMod (p ^ (j / 2)))ˣ :=
  Finset.univ.filter (fun η => η ∈ Delta p (j / 2) ∧ HasRepOfHeight p (j / 2) η (6 * Zpar p β ^ 3))

lemma card_R0set (β : ℝ) : (R0set p j β).card = R0 p j β := rfl

/-- **(D3)** three independent solutions: every `η_l/η_0` has a representative of height
`≤ 6Z³` modulo `Q` -/
lemma D3_rep (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) (hD : D3 p j β η)
    (hsize : 6 * Zpar p β ^ 3 < (p : ℝ) ^ (j - j / 2)) (l : Fin 4) :
    HasRepOfHeight p (j / 2) (red p j (η l * (η 0)⁻¹)) (6 * Zpar p β ^ 3) := by
  obtain ⟨n₁, h₁, n₂, h₂, n₃, h₃, hind⟩ := hD
  set nn : Fin 3 → Fin 4 → ℕ := ![n₁, n₂, n₃]
  have hsol : ∀ i, nn i ∈ Sol p j β η := by
    intro i; fin_cases i <;> assumption
  set x : Fin 3 → Fin 4 → ℤ := fun i l => (nn i l : ℤ)
  have hxq : (fun i => fun l => (x i l : ℚ)) = ![toQ n₁, toQ n₂, toQ n₃] := by
    funext i l; fin_cases i <;> simp [x, nn, toQ]
  obtain ⟨k0, hk0⟩ := exists_mv_ne_zero x (by rw [hxq]; exact hind)
  set Zf : ℤ := ((⌊Zpar p β⌋₊ : ℕ) : ℤ)
  have hZf : (Zf : ℝ) ≤ Zpar p β := by
    simp only [Zf, Int.cast_natCast]; exact Nat.floor_le (Real.exp_pos _).le
  have hxA : ∀ i l, |x i l| ≤ Zf := by
    intro i l
    have := (Sol_bound p j (hsol i) l).2
    simp only [x, Zf, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast this
  have hmvb : ∀ k, |((mv x k : ℤ) : ℝ)| ≤ 6 * Zpar p β ^ 3 := by
    intro k
    have h := abs_mv_le x Zf hxA k
    have h' : |((mv x k : ℤ) : ℝ)| ≤ 6 * (Zf : ℝ) ^ 3 := by exact_mod_cast h
    have hZ0 : (0 : ℝ) ≤ Zf := by positivity
    calc |((mv x k : ℤ) : ℝ)| ≤ 6 * (Zf : ℝ) ^ 3 := h'
      _ ≤ 6 * Zpar p β ^ 3 := by gcongr
  -- the congruences modulo `q`
  set xz : Fin 3 → Fin 4 → ZMod (p ^ j) := fun i l => ((x i l : ℤ) : ZMod (p ^ j))
  have hrows : ∀ i, ∑ l, xz i l * (η l : ZMod (p ^ j)) = 0 := by
    intro i
    have := ((mem_Sol p j).mp (hsol i)).2
    simp only [xz, x, Int.cast_natCast]
    rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hcross : ∀ a b : Fin 4, ((mv x a : ℤ) : ZMod (p ^ j)) * η b = ((mv x b : ℤ) : ZMod (p ^ j)) * η a := by
    intro a b
    have := mv_cross xz (fun l => (η l : ZMod (p ^ j))) (η 0).isUnit hrows a b
    have e : ∀ c, ((mv x c : ℤ) : ZMod (p ^ j)) = mv xz c := fun c =>
      mv_map (Int.castRingHom (ZMod (p ^ j))) x c
    rw [e, e]; exact this
  have hq : 6 * Zpar p β ^ 3 < (p : ℝ) ^ j := by
    refine lt_of_lt_of_le hsize (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      (Nat.sub_le _ _))
  -- all minors are nonzero
  have hall : ∀ k, mv x k ≠ 0 := by
    intro k hk
    apply hk0
    have h1 := hcross k0 k
    rw [hk, Int.cast_zero, zero_mul] at h1
    have h2 : ((mv x k0 : ℤ) : ZMod (p ^ j)) = 0 := by
      exact (η k).isUnit.mul_left_eq_zero.mp h1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    by_contra hne
    have := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr h2)
    have h3 : ((p ^ j : ℕ) : ℝ) ≤ |((mv x k0 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast this
    push_cast at h3
    linarith [hmvb k0]
  exact ratio_rep p j (η l) (η 0) (mv x 0) (mv x l) (hall 0) (hall l) _ (hmvb 0) (hmvb l) hsize
    (hcross 0 l)

/-- **(D3 count)** at most `(p-1) R₀³` tuples have three independent solutions -/
lemma D3_count (β : ℝ) (hj : 2 ≤ j) (hsize : 6 * Zpar p β ^ 3 < (p : ℝ) ^ (j - j / 2)) :
    (((T4 p j).filter (D3 p j β)).card : ℝ) ≤ ((p : ℝ) - 1) * (R0 p j β : ℝ) ^ 3 := by
  have hΔ : ∀ η ∈ T4 p j, ∀ k, η k ∈ Delta p j := fun η hη k => by
    have := Fintype.mem_piFinset.mp hη k; simpa [Ds] using this
  set φ : (Fin 4 → (ZMod (p ^ j))ˣ) → (ZMod (p ^ j))ˣ × ((ZMod (p ^ (j / 2)))ˣ ×
      ((ZMod (p ^ (j / 2)))ˣ × (ZMod (p ^ (j / 2)))ˣ)) := fun η =>
    (η 0, red p j (η 1 * (η 0)⁻¹), red p j (η 2 * (η 0)⁻¹), red p j (η 3 * (η 0)⁻¹))
  have hcard := Finset.card_le_card_of_injOn (s := (T4 p j).filter (D3 p j β))
    (t := Ds p j ×ˢ (R0set p j β ×ˢ (R0set p j β ×ˢ R0set p j β))) φ ?_ ?_
  · rw [Finset.card_product, Finset.card_product, Finset.card_product, card_R0set] at hcard
    have h1 : (((T4 p j).filter (D3 p j β)).card : ℝ) ≤
        ((Ds p j).card : ℝ) * ((R0 p j β : ℝ) * ((R0 p j β : ℝ) * (R0 p j β : ℝ))) := by
      exact_mod_cast hcard
    rw [card_Ds p j (by omega)] at h1
    calc _ ≤ _ := h1
      _ = _ := by ring
  · intro η hη
    obtain ⟨hT, hD⟩ := Finset.mem_filter.mp hη
    have hmem : ∀ l : Fin 4, red p j (η l * (η 0)⁻¹) ∈ R0set p j β := fun l =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        red_mem p j _ (mul_mem (hΔ η hT l) (inv_mem (hΔ η hT 0))), D3_rep p j β η hD hsize l⟩
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hT 0, Finset.mem_product.mpr
      ⟨hmem 1, Finset.mem_product.mpr ⟨hmem 2, hmem 3⟩⟩⟩
  · intro η hη η' hη' he
    obtain ⟨hT, -⟩ := Finset.mem_filter.mp hη
    obtain ⟨hT', -⟩ := Finset.mem_filter.mp hη'
    simp only [φ, Prod.mk.injEq] at he
    obtain ⟨h0, h1, h2, h3⟩ := he
    have key : ∀ l : Fin 4, red p j (η l * (η 0)⁻¹) = red p j (η' l * (η' 0)⁻¹) → η l = η' l := by
      intro l hl
      have := red_injOn p j hj (mul_mem (hΔ η hT l) (inv_mem (hΔ η hT 0)))
        (mul_mem (hΔ η' hT' l) (inv_mem (hΔ η' hT' 0))) hl
      rw [h0] at this
      exact mul_right_cancel this
    funext k
    fin_cases k
    · exact h0
    · exact key 1 h1
    · exact key 2 h2
    · exact key 3 h3

/-- the gcd of the coordinates -/
def gcd4 (n : Fin 4 → ℕ) : ℕ := Finset.univ.gcd n

/-- on a line through `0`, the gcd of the coordinates determines the point -/
lemma gcd4_injOn {S : Finset (Fin 4 → ℕ)} (hpos : ∀ n ∈ S, ∀ k, 1 ≤ n k)
    (hprop : ∀ n ∈ S, ∀ m ∈ S, ∀ a b : Fin 4, n a * m b = n b * m a) :
    Set.InjOn gcd4 (S : Set (Fin 4 → ℕ)) := by
  intro n hn m hm hg
  rw [Finset.mem_coe] at hn hm
  have key : n 0 * gcd4 m = gcd4 n * m 0 := by
    unfold gcd4
    rw [← normalize_eq (n 0), ← Finset.gcd_mul_left, ← normalize_eq (m 0), ← Finset.gcd_mul_right]
    congr 1; funext k
    exact hprop n hn m hm 0 k
  have hg0 : 0 < gcd4 n := by
    unfold gcd4
    rw [Nat.pos_iff_ne_zero, Ne, Finset.gcd_eq_zero_iff]
    intro h; have := h 0 (Finset.mem_univ _); have := hpos n hn 0; omega
  rw [hg] at key hg0
  have h0 : n 0 = m 0 := by
    have := key; rw [mul_comm (gcd4 m)] at this
    exact Nat.eq_of_mul_eq_mul_right hg0 this
  funext k
  have h1 := hprop n hn m hm k 0
  rw [h0] at h1
  have hm0 := hpos m hm 0
  have : n k * m 0 = m k * m 0 := by rw [h1]; ring
  exact Nat.eq_of_mul_eq_mul_right hm0 this

lemma gcd4_le (n : Fin 4 → ℕ) (k : Fin 4) (hn : 1 ≤ n k) : gcd4 n ≤ n k :=
  Nat.le_of_dvd hn (Finset.gcd_dvd (Finset.mem_univ k))

lemma one_le_gcd4 (n : Fin 4 → ℕ) (hn : 1 ≤ n 0) : 1 ≤ gcd4 n := by
  unfold gcd4
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.gcd_eq_zero_iff]
  intro h; have := h 0 (Finset.mem_univ _); omega

/-- the constant `Σ_{t ≥ 1} t^{-9/8}` -/
noncomputable def zeta98 : ℝ := ∑' t : ℕ, (t : ℝ) ^ (-(9 / 8 : ℝ))

lemma summable98 : Summable (fun t : ℕ => (t : ℝ) ^ (-(9 / 8 : ℝ))) :=
  Real.summable_nat_rpow.mpr (by norm_num)

/-- **(line bound)** pairwise proportional positive points with weights
`g(n) ≤ C ∏ n_k^{-3/8}`, vanishing unless `n_0 > Y'`, have total weight `≤ C ζ(9/8) Y'^{-3/8}` -/
lemma line_sum (S : Finset (Fin 4 → ℕ)) (hpos : ∀ n ∈ S, ∀ k, 1 ≤ n k)
    (hprop : ∀ n ∈ S, ∀ m ∈ S, ∀ a b : Fin 4, n a * m b = n b * m a)
    (g : (Fin 4 → ℕ) → ℝ) (C Y' : ℝ) (hY' : 0 < Y') (hC : 0 ≤ C)
    (hg : ∀ n ∈ S, g n ≤ C * ∏ k, ((n k : ℝ)) ^ (-(3 / 8 : ℝ)))
    (hg0 : ∀ n ∈ S, (n 0 : ℝ) ≤ Y' → g n ≤ 0) :
    ∑ n ∈ S, g n ≤ C * zeta98 * Y' ^ (-(3 / 8 : ℝ)) := by
  have hpt : ∀ n ∈ S, g n ≤ C * Y' ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(9 / 8 : ℝ)) := by
    intro n hn
    have hG1 : (1 : ℝ) ≤ gcd4 n := by exact_mod_cast one_le_gcd4 n (hpos n hn 0)
    by_cases hY : (n 0 : ℝ) ≤ Y'
    · exact (hg0 n hn hY).trans (by positivity)
    push Not at hY
    refine (hg n hn).trans ?_
    rw [Fin.prod_univ_four, show C * Y' ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(9 / 8 : ℝ)) =
      C * (Y' ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(9 / 8 : ℝ))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hk : ∀ k : Fin 4, ((n k : ℝ)) ^ (-(3 / 8 : ℝ)) ≤ (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) := by
      intro k
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by exact_mod_cast gcd4_le n k (hpos n hn k))
        (by norm_num)
    have h0 : ((n 0 : ℝ)) ^ (-(3 / 8 : ℝ)) ≤ Y' ^ (-(3 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hY' hY.le (by norm_num)
    have hpos' : ∀ k : Fin 4, 0 ≤ ((n k : ℝ)) ^ (-(3 / 8 : ℝ)) := fun k => by positivity
    have e : (gcd4 n : ℝ) ^ (-(9 / 8 : ℝ)) = (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) *
        (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; norm_num
    rw [e]
    calc ((n 0 : ℝ)) ^ (-(3 / 8 : ℝ)) * ((n 1 : ℝ)) ^ (-(3 / 8 : ℝ)) *
          ((n 2 : ℝ)) ^ (-(3 / 8 : ℝ)) * ((n 3 : ℝ)) ^ (-(3 / 8 : ℝ))
        ≤ Y' ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) *
          (gcd4 n : ℝ) ^ (-(3 / 8 : ℝ)) :=
          mul_le_mul (mul_le_mul (mul_le_mul h0 (hk 1) (hpos' 1) (by positivity)) (hk 2) (hpos' 2)
            (by positivity)) (hk 3) (hpos' 3) (by positivity)
      _ = _ := by ring
  calc ∑ n ∈ S, g n ≤ ∑ n ∈ S, C * Y' ^ (-(3 / 8 : ℝ)) * (gcd4 n : ℝ) ^ (-(9 / 8 : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = C * Y' ^ (-(3 / 8 : ℝ)) * ∑ t ∈ S.image gcd4, (t : ℝ) ^ (-(9 / 8 : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_image (fun a ha b hb h => gcd4_injOn hpos hprop ha hb h)]
    _ ≤ C * Y' ^ (-(3 / 8 : ℝ)) * zeta98 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact summable98.sum_le_tsum _ (fun t _ => by positivity)
    _ = _ := by ring

open LatAux in
/-- a subgroup of `ℤ²` with an integral basis `(u, w)` has index `|det(u, w)|` -/
lemma index_of_pair (Λ : AddSubgroup (ℤ × ℤ)) (u w : ℤ × ℤ) (hu : u ∈ Λ) (hw : w ∈ Λ)
    (hd : det2 u w ≠ 0) (hspan : ∀ x ∈ Λ, ∃ a b : ℤ, x = a • u + b • w) :
    Λ.index = (det2 u w).natAbs := by
  let u' : Λ := ⟨u, hu⟩
  let w' : Λ := ⟨w, hw⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp [det2] at hd
  have hli : LinearIndependent ℤ ![u', w'] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : s • u + t • w = 0 := by
      have := congrArg Subtype.val hst; simpa [u', w'] using this
    have h2 := congrArg (det2 u) h1
    rw [det2_add, det2_zsmul, det2_zsmul, det2_self] at h2
    simp only [mul_zero, zero_add, det2, Prod.fst_zero, Prod.snd_zero, sub_self] at h2
    have ht : t = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h hd
    subst ht
    rw [zero_smul, add_zero] at h1
    exact ⟨(smul_eq_zero.mp h1).resolve_right hu0, rfl⟩
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range ![u', w']) := by
    rintro ⟨x, hx⟩ -
    obtain ⟨a, b, hab⟩ := hspan x hx
    have hxe : (⟨x, hx⟩ : Λ) = a • u' + b • w' := by
      apply Subtype.ext
      simp only [u', w', AddSubgroup.coe_add, AddSubgroup.coe_zsmul]; exact hab
    rw [hxe]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let bN : Module.Basis (Fin 2) ℤ Λ := Module.Basis.mk hli hsp
  have hidx := AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ) Λ bN
  have hdet : (Module.Basis.finTwoProd ℤ).det (fun i => (bN i : ℤ × ℤ)) = det2 u w := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [bN, u', w', Module.Basis.toMatrix_apply, det2]
    ring
  rw [hdet] at hidx
  exact hidx

/-- the integer vector of `n` -/
def toZ (n : Fin 4 → ℕ) : Fin 4 → ℤ := fun k => (n k : ℤ)

/-- a pair `(r₁, r₂)` satisfying the congruence and generating every solution over `ℤ` -/
def PB (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) (r1 r2 : Fin 4 → ℤ) : Prop :=
  (∑ k, (η k : ZMod (p ^ j)) * (r1 k : ZMod (p ^ j)) = 0) ∧
    (∑ k, (η k : ZMod (p ^ j)) * (r2 k : ZMod (p ^ j)) = 0) ∧
      ∀ x ∈ Sol p j β η, ∃ a b : ℤ, toZ x = a • r1 + b • r2

lemma pair_indep (n m : Fin 4 → ℕ) (i0 l0 : Fin 4)
    (hdet : (n i0 : ℤ) * m l0 - n l0 * m i0 ≠ 0) : LinearIndependent ℚ ![toQ n, toQ m] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrFun hst i0
  have h2 := congrFun hst l0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toQ, Pi.zero_apply] at h1 h2
  have hd : ((n i0 : ℚ) * m l0 - n l0 * m i0) ≠ 0 := by exact_mod_cast hdet
  constructor
  · have : s * ((n i0 : ℚ) * m l0 - n l0 * m i0) = 0 := by linear_combination (m l0 : ℚ) * h1 - (m i0 : ℚ) * h2
    exact (mul_eq_zero.mp this).resolve_right hd
  · have : t * ((n i0 : ℚ) * m l0 - n l0 * m i0) = 0 := by linear_combination (n i0 : ℚ) * h2 - (n l0 : ℚ) * h1
    exact (mul_eq_zero.mp this).resolve_right hd

lemma mem_span_of_not_D3 {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} (hD3 : ¬ D3 p j β η)
    {n m : Fin 4 → ℕ} (hn : n ∈ Sol p j β η) (hm : m ∈ Sol p j β η)
    (hind : LinearIndependent ℚ ![toQ n, toQ m]) {x : Fin 4 → ℕ} (hx : x ∈ Sol p j β η) :
    toQ x ∈ Submodule.span ℚ (Set.range ![toQ n, toQ m]) := by
  by_contra h
  exact hD3 ⟨x, hx, n, hn, m, hm, hind.finCons h⟩

/-- **(plane basis)** without three independent solutions, two non-proportional solutions give a
pair `(r₁, r₂)` with property `PB` -/
lemma exists_PB (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) (hD3 : ¬ D3 p j β η)
    {n m : Fin 4 → ℕ} (hn : n ∈ Sol p j β η) (hm : m ∈ Sol p j β η) (i0 l0 : Fin 4)
    (hdet : (n i0 : ℤ) * m l0 - n l0 * m i0 ≠ 0) : ∃ r1 r2 : Fin 4 → ℤ, PB p j β η r1 r2 := by
  have hind := pair_indep n m i0 l0 hdet
  set V := Submodule.span ℚ (Set.range ![toQ n, toQ m])
  have hsolV : ∀ x ∈ Sol p j β η, toQ x ∈ V := fun x hx =>
    mem_span_of_not_D3 p j hD3 hn hm hind hx
  set L := AddSubgroup.closure (toZ '' (Sol p j β η : Set (Fin 4 → ℕ)))
  have hL : ∀ z ∈ L, (fun k => (z k : ℚ)) ∈ V ∧
      ∑ k, (η k : ZMod (p ^ j)) * (z k : ZMod (p ^ j)) = 0 := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨?_, ?_⟩
      · have := hsolV y hy
        convert this using 1
        funext k; simp [toQ, toZ]
      · have := ((mem_Sol p j).mp hy).2
        simpa [toZ] using this
    | zero =>
      refine ⟨?_, by simp⟩
      convert V.zero_mem using 1
    | add x y _ _ hx hy =>
      refine ⟨?_, ?_⟩
      · have := V.add_mem hx.1 hy.1
        convert this using 1
        funext k; simp
      · simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, hx.2, hy.2,
          add_zero]
    | neg x _ hx =>
      refine ⟨?_, ?_⟩
      · have := V.neg_mem hx.1
        convert this using 1
        funext k; simp
      · simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, hx.2, neg_zero]
  set π0 : (Fin 4 → ℤ) →+ ℤ × ℤ :=
    { toFun := fun z => (z i0, z l0), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hinj : ∀ z ∈ L, π0 z = 0 → z = 0 := by
    intro z hz h0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hL z hz).1
    rw [Fin.sum_univ_two] at hc
    have e1 := congrFun hc i0
    have e2 := congrFun hc l0
    have z1 : z i0 = 0 := congrArg Prod.fst h0
    have z2 : z l0 = 0 := congrArg Prod.snd h0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, toQ, z1, z2, Int.cast_zero] at e1 e2
    have hd : ((n i0 : ℚ) * m l0 - n l0 * m i0) ≠ 0 := by exact_mod_cast hdet
    have hc0 : c 0 = 0 := by
      have : c 0 * ((n i0 : ℚ) * m l0 - n l0 * m i0) = 0 := by
        linear_combination (m l0 : ℚ) * e1 - (m i0 : ℚ) * e2
      exact (mul_eq_zero.mp this).resolve_right hd
    have hc1 : c 1 = 0 := by
      have : c 1 * ((n i0 : ℚ) * m l0 - n l0 * m i0) = 0 := by
        linear_combination (n i0 : ℚ) * e2 - (n l0 : ℚ) * e1
      exact (mul_eq_zero.mp this).resolve_right hd
    rw [hc0, hc1, zero_smul, zero_smul, add_zero] at hc
    funext k
    have := congrFun hc k
    simp only [Pi.zero_apply] at this
    exact_mod_cast this.symm
  set Λ0 := L.map π0
  have hnL : toZ n ∈ L := AddSubgroup.subset_closure ⟨n, hn, rfl⟩
  have hmL : toZ m ∈ L := AddSubgroup.subset_closure ⟨m, hm, rfl⟩
  have hdet2 : LatAux.det2 (π0 (toZ n)) (π0 (toZ m)) ≠ 0 := by
    simpa [LatAux.det2, π0, toZ] using hdet
  have hfin : Λ0.FiniteIndex := by
    set K := AddSubgroup.zmultiples (π0 (toZ n)) ⊔ AddSubgroup.zmultiples (π0 (toZ m))
    have hK : K.index = (LatAux.det2 (π0 (toZ n)) (π0 (toZ m))).natAbs := by
      refine index_of_pair K _ _ (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _))
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)) hdet2 fun x hx => ?_
      obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
      obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
      obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
      exact ⟨a, b, rfl⟩
    have hKle : K ≤ Λ0 := sup_le
      (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_map_of_mem π0 hnL))
      (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_map_of_mem π0 hmL))
    refine ⟨fun h0 => ?_⟩
    have := AddSubgroup.index_dvd_of_le hKle
    rw [h0, zero_dvd_iff, hK] at this
    exact hdet2 (Int.natAbs_eq_zero.mp this)
  obtain ⟨v, hv, hv0, hmin⟩ := LatAux.exists_shortest Λ0
  have hprim := LatAux.shortest_prim Λ0 hv hv0 hmin
  obtain ⟨-, w, hw, hvw⟩ := LatAux.line_structure Λ0 hv0 hv hprim
  obtain ⟨r1, hr1, hr1v⟩ := AddSubgroup.mem_map.mp hv
  obtain ⟨r2, hr2, hr2w⟩ := AddSubgroup.mem_map.mp hw
  refine ⟨r1, r2, (hL r1 hr1).2, (hL r2 hr2).2, fun x hx => ?_⟩
  have hxL : toZ x ∈ L := AddSubgroup.subset_closure ⟨x, hx, rfl⟩
  obtain ⟨a, b, hab⟩ := LatAux.repr_of_mem Λ0 hv hw hv0 hprim hvw
    (AddSubgroup.mem_map_of_mem π0 hxL)
  refine ⟨a, b, ?_⟩
  have hz : toZ x - (a • r1 + b • r2) ∈ L :=
    L.sub_mem hxL (L.add_mem (L.zsmul_mem hr1 a) (L.zsmul_mem hr2 b))
  have := hinj _ hz (by rw [map_sub, map_add, map_zsmul, map_zsmul, hr1v, hr2w, hab, sub_self])
  exact sub_eq_zero.mp this

/-- the `2 × 2` minors of the pair `(r₁, r₂)` -/
def Dm (r1 r2 : Fin 4 → ℤ) (i l : Fin 4) : ℤ := r1 i * r2 l - r1 l * r2 i

lemma Dm_swap (r1 r2 : Fin 4 → ℤ) (i l : Fin 4) : Dm r1 r2 l i = - Dm r1 r2 i l := by
  unfold Dm; ring

/-- **(P0)** `Σ_k η_k D_{kl} ≡ 0 (q)` -/
lemma sum_Dm {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ} (h : PB p j β η r1 r2)
    (l : Fin 4) : ∑ k, (η k : ZMod (p ^ j)) * ((Dm r1 r2 k l : ℤ) : ZMod (p ^ j)) = 0 := by
  obtain ⟨h1, h2, -⟩ := h
  have : ∑ k, (η k : ZMod (p ^ j)) * ((Dm r1 r2 k l : ℤ) : ZMod (p ^ j)) =
      (r2 l : ZMod (p ^ j)) * ∑ k, (η k : ZMod (p ^ j)) * (r1 k : ZMod (p ^ j)) -
        (r1 l : ZMod (p ^ j)) * ∑ k, (η k : ZMod (p ^ j)) * (r2 k : ZMod (p ^ j)) := by
    simp only [Dm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [this, h1, h2]; ring

/-- **(P2)** no column vanishes -/
lemma col_ne_zero {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ} (h : PB p j β η r1 r2)
    {n : Fin 4 → ℕ} (hn : n ∈ Sol p j β η) (k : Fin 4) : r1 k ≠ 0 ∨ r2 k ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨a, b, hab⟩ := h.2.2 n hn
  have := congrFun hab k
  simp only [toZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc.1, hc.2, mul_zero, add_zero] at this
  have := (Sol_bound p j hn k).1
  omega

lemma fin4_cover : ∀ a b c d k : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    k = a ∨ k = b ∨ k = c ∨ k = d := by decide

/-- **(P3)** no three columns are proportional (else a nonzero solution supported on one
coordinate would be smaller than `q`) -/
lemma not_three_prop {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ}
    (h : PB p j β η r1 r2) {n m : Fin 4 → ℕ} (hn : n ∈ Sol p j β η) (hm : m ∈ Sol p j β η)
    {i0 l0 : Fin 4} (hdet : (n i0 : ℤ) * m l0 - n l0 * m i0 ≠ 0)
    (hZ : Zpar p β ^ 2 < (p : ℝ) ^ j)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h1 : Dm r1 r2 a b = 0) (h2 : Dm r1 r2 a c = 0) : False := by
  obtain ⟨a1, b1, e1⟩ := h.2.2 n hn
  obtain ⟨a2, b2, e2⟩ := h.2.2 m hm
  set x : Fin 4 → ℤ := (m a : ℤ) • toZ n - (n a : ℤ) • toZ m
  set α := (m a : ℤ) * a1 - n a * a2
  set β' := (m a : ℤ) * b1 - n a * b2
  have hx : ∀ k, x k = α * r1 k + β' * r2 k := by
    intro k
    have f1 := congrFun e1 k
    have f2 := congrFun e2 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at f1 f2
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f1, f2, α, β']
    ring
  have hxa : x a = 0 := by simp [x, toZ]; ring
  have hcol := col_ne_zero p j h hn a
  -- proportional columns kill the coordinate
  have hkill : ∀ e, Dm r1 r2 a e = 0 → x e = 0 := by
    intro e he
    unfold Dm at he
    have u1 : x e * r1 a = 0 := by
      rw [hx e]; have := hx a; rw [hxa] at this
      linear_combination (r1 e) * this.symm + β' * he
    have u2 : x e * r2 a = 0 := by
      rw [hx e]; have := hx a; rw [hxa] at this
      linear_combination (r2 e) * this.symm - α * he
    rcases hcol with h' | h'
    · exact (mul_eq_zero.mp u1).resolve_right h'
    · exact (mul_eq_zero.mp u2).resolve_right h'
  have hxb := hkill b h1
  have hxc := hkill c h2
  -- the congruence for `x`
  have hcong : ∑ k, (η k : ZMod (p ^ j)) * ((x k : ℤ) : ZMod (p ^ j)) = 0 := by
    have hn' := ((mem_Sol p j).mp hn).2
    have hm' := ((mem_Sol p j).mp hm).2
    have : ∑ k, (η k : ZMod (p ^ j)) * ((x k : ℤ) : ZMod (p ^ j)) =
        (m a : ZMod (p ^ j)) * ∑ k, (η k : ZMod (p ^ j)) * (n k : ZMod (p ^ j)) -
          (n a : ZMod (p ^ j)) * ∑ k, (η k : ZMod (p ^ j)) * (m k : ZMod (p ^ j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [x, toZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [this, hn', hm']; ring
  have hcover := fin4_cover a b c d
  have hsum : ∑ k, (η k : ZMod (p ^ j)) * ((x k : ℤ) : ZMod (p ^ j)) =
      (η d : ZMod (p ^ j)) * ((x d : ℤ) : ZMod (p ^ j)) := by
    rw [Finset.sum_eq_single d]
    · intro k _ hk
      rcases hcover k hab hac had hbc hbd hcd with rfl | rfl | rfl | rfl
      · rw [hxa]; simp
      · rw [hxb]; simp
      · rw [hxc]; simp
      · exact absurd rfl hk
    · simp
  rw [hsum] at hcong
  have hxd0 : ((x d : ℤ) : ZMod (p ^ j)) = 0 := (η d).isUnit.mul_right_eq_zero.mp hcong
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hxd0
  -- `|x_d| ≤ Z² < q`
  have hbnd : |((x d : ℤ) : ℝ)| < (p : ℝ) ^ j := by
    have bn := Sol_bound p j hn
    have bm := Sol_bound p j hm
    have hZf : (⌊Zpar p β⌋₊ : ℝ) ≤ Zpar p β := Nat.floor_le (Real.exp_pos _).le
    have e : ((x d : ℤ) : ℝ) = (m a : ℝ) * n d - n a * m d := by simp [x, toZ]
    rw [e, abs_lt]
    have t1 : (m a : ℝ) * n d ≤ Zpar p β ^ 2 := by
      have := (bm a).2; have := (bn d).2
      have h1' : (m a : ℝ) ≤ Zpar p β := le_trans (by exact_mod_cast (bm a).2) hZf
      have h2' : (n d : ℝ) ≤ Zpar p β := le_trans (by exact_mod_cast (bn d).2) hZf
      nlinarith [Nat.cast_nonneg (α := ℝ) (m a), Nat.cast_nonneg (α := ℝ) (n d)]
    have t2 : (n a : ℝ) * m d ≤ Zpar p β ^ 2 := by
      have h1' : (n a : ℝ) ≤ Zpar p β := le_trans (by exact_mod_cast (bn a).2) hZf
      have h2' : (m d : ℝ) ≤ Zpar p β := le_trans (by exact_mod_cast (bm d).2) hZf
      nlinarith [Nat.cast_nonneg (α := ℝ) (n a), Nat.cast_nonneg (α := ℝ) (m d)]
    have t3 : (0 : ℝ) ≤ (m a : ℝ) * n d := by positivity
    have t4 : (0 : ℝ) ≤ (n a : ℝ) * m d := by positivity
    constructor <;> linarith
  have hxd : x d = 0 := by
    by_contra hne
    have := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hxd0)
    have h3 : ((p ^ j : ℕ) : ℝ) ≤ |((x d : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast this
    push_cast at h3
    linarith
  -- so `x = 0`, i.e. `n, m` are proportional
  have hx0 : ∀ k, (m a : ℤ) * n k = n a * m k := by
    intro k
    have : x k = 0 := by
      rcases hcover k hab hac had hbc hbd hcd with rfl | rfl | rfl | rfl
      · exact hxa
      · exact hxb
      · exact hxc
      · exact hxd
    simpa [x, toZ, sub_eq_zero] using this
  apply hdet
  have hna : (n a : ℤ) ≠ 0 := by have := (Sol_bound p j hn a).1; omega
  have : (n a : ℤ) * ((n i0 : ℤ) * m l0 - n l0 * m i0) = 0 := by
    have u := hx0 l0; have v := hx0 i0
    linear_combination (n i0 : ℤ) * u.symm - (n l0 : ℤ) * v.symm
  exact (mul_eq_zero.mp this).resolve_left hna

/-- a partition of the positions into two pairs, both with nonzero minor, one of them `> p^B` -/
def GoodPart (B : ℝ) (r1 r2 : Fin 4 → ℤ) : Prop :=
  ∃ i l m r : Fin 4, i ≠ l ∧ i ≠ m ∧ i ≠ r ∧ l ≠ m ∧ l ≠ r ∧ m ≠ r ∧
    Dm r1 r2 i l ≠ 0 ∧ Dm r1 r2 m r ≠ 0 ∧ (p : ℝ) ^ B < |((Dm r1 r2 i l : ℤ) : ℝ)|

lemma exists_compl : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4,
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ c < d := by decide

/-- **(bad plane)** with no close pair and no good partition, all six minors are nonzero -/
lemma all_Dm_ne_zero (B : ℝ) {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ}
    (h : PB p j β η r1 r2) {n m : Fin 4 → ℕ} (hn : n ∈ Sol p j β η) (hm : m ∈ Sol p j β η)
    {i0 l0 : Fin 4} (hdet : (n i0 : ℤ) * m l0 - n l0 * m i0 ≠ 0)
    (hZ : Zpar p β ^ 2 < (p : ℝ) ^ j) (hB : (p : ℝ) ^ B < (p : ℝ) ^ (j - j / 2))
    (hNC : NC p j B η) (hbad : ¬ GoodPart p B r1 r2) (a b : Fin 4) (hab : a ≠ b) :
    Dm r1 r2 a b ≠ 0 := by
  intro h0
  obtain ⟨c, d, hac, had, hbc, hbd, hcd, hlt⟩ := exists_compl a b hab
  have T := not_three_prop p j h hn hm hdet hZ
  have hac' : Dm r1 r2 a c ≠ 0 := fun h1 => T a b c d hab hac had hbc hbd hcd h0 h1
  have had' : Dm r1 r2 a d ≠ 0 := fun h1 => T a b d c hab had hac hbd hbc hcd.symm h0 h1
  have h0' : Dm r1 r2 b a = 0 := by rw [Dm_swap, h0, neg_zero]
  have hbc' : Dm r1 r2 b c ≠ 0 := fun h1 => T b a c d hab.symm hbc hbd hac had hcd h0' h1
  have hbd' : Dm r1 r2 b d ≠ 0 := fun h1 => T b a d c hab.symm hbd hbc had hac hcd.symm h0' h1
  -- the bad partitions bound the minors
  have hsmall : ∀ i l m r : Fin 4, i ≠ l → i ≠ m → i ≠ r → l ≠ m → l ≠ r → m ≠ r →
      Dm r1 r2 i l ≠ 0 → Dm r1 r2 m r ≠ 0 → |((Dm r1 r2 i l : ℤ) : ℝ)| ≤ (p : ℝ) ^ B := by
    intro i l m r h1 h2 h3 h4 h5 h6 h7 h8
    by_contra hc
    exact hbad ⟨i, l, m, r, h1, h2, h3, h4, h5, h6, h7, h8, lt_of_not_ge hc⟩
  have sca : |((Dm r1 r2 c a : ℤ) : ℝ)| ≤ (p : ℝ) ^ B := by
    rw [Dm_swap, Int.cast_neg, abs_neg]
    exact hsmall a c b d hac hab had hbc.symm hcd hbd hac' hbd'
  have sda : |((Dm r1 r2 d a : ℤ) : ℝ)| ≤ (p : ℝ) ^ B := by
    rw [Dm_swap, Int.cast_neg, abs_neg]
    exact hsmall a d b c had hab hac hbd.symm hcd.symm hbc had' hbc'
  -- the relation `η_c D_{ca} + η_d D_{da} ≡ 0`
  have hrel := sum_Dm p j h a
  have hcover := fun k => fin4_cover a b c d k hab hac had hbc hbd hcd
  have hsum : ∑ k, (η k : ZMod (p ^ j)) * ((Dm r1 r2 k a : ℤ) : ZMod (p ^ j)) =
      (η c : ZMod (p ^ j)) * ((Dm r1 r2 c a : ℤ) : ZMod (p ^ j)) +
        (η d : ZMod (p ^ j)) * ((Dm r1 r2 d a : ℤ) : ZMod (p ^ j)) := by
    rw [← Finset.sum_pair (f := fun k => (η k : ZMod (p ^ j)) * ((Dm r1 r2 k a : ℤ) : ZMod (p ^ j)))
      hcd]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases hcover k with rfl | rfl | rfl | rfl
    · simp [Dm]
    · rw [h0']; simp
    · exact absurd rfl hk.1
    · exact absurd rfl hk.2
  rw [hsum] at hrel
  have hca0 : Dm r1 r2 c a ≠ 0 := by rw [Dm_swap]; exact neg_ne_zero.mpr hac'
  have hda0 : Dm r1 r2 d a ≠ 0 := by rw [Dm_swap]; exact neg_ne_zero.mpr had'
  have hrr := ratio_rep p j (η c) (η d) (Dm r1 r2 c a) (-Dm r1 r2 d a) hca0 (neg_ne_zero.mpr hda0)
    _ sca (by rw [Int.cast_neg, abs_neg]; exact sda) hB
    (by push_cast; linear_combination hrel)
  have hcl : Cl p j B (η c) (η d) := Or.inr hrr
  exact hNC (c, d) (by simp [PR, hlt]) hcl

/-- with no good partition and all minors nonzero, all minors are `≤ p^B` -/
lemma all_Dm_small (B : ℝ) {r1 r2 : Fin 4 → ℤ} (hbad : ¬ GoodPart p B r1 r2)
    (hnz : ∀ a b : Fin 4, a ≠ b → Dm r1 r2 a b ≠ 0) (a b : Fin 4) (hab : a ≠ b) :
    |((Dm r1 r2 a b : ℤ) : ℝ)| ≤ (p : ℝ) ^ B := by
  obtain ⟨c, d, hac, had, hbc, hbd, hcd, -⟩ := exists_compl a b hab
  by_contra hc
  exact hbad ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hnz a b hab, hnz c d hcd, lt_of_not_ge hc⟩

/-- the elements counted by Lemma 3 -/
noncomputable def SpanSet (B : ℝ) (x : (ZMod (p ^ j))ˣ) : Finset (ZMod (p ^ j))ˣ :=
  Finset.univ.filter (fun z : (ZMod (p ^ j))ˣ => z ∈ Delta p j ∧
    ∃ a b d : ℤ, (d : ZMod (p ^ j)) * (z : ZMod (p ^ j)) = a + b * (x : ZMod (p ^ j)) ∧ 0 < |d| ∧
      (|d| : ℝ) ≤ (p : ℝ) ^ B ∧ (|a| : ℝ) ≤ (p : ℝ) ^ B ∧ (|b| : ℝ) ≤ (p : ℝ) ^ B)

/-- **(bad plane ⟹ Lemma 3)** `η_l/η_0 ∈ SpanSet(η_1/η_0)` for `l = 2, 3` -/
lemma bad_rep (B : ℝ) {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ}
    (h : PB p j β η r1 r2) (hΔ : ∀ k, η k ∈ Delta p j)
    (hnz : ∀ a b : Fin 4, a ≠ b → Dm r1 r2 a b ≠ 0)
    (hsm : ∀ a b : Fin 4, a ≠ b → |((Dm r1 r2 a b : ℤ) : ℝ)| ≤ (p : ℝ) ^ B)
    (l l' : Fin 4) (hl : l = 2 ∧ l' = 3 ∨ l = 3 ∧ l' = 2) :
    η l * (η 0)⁻¹ ∈ SpanSet p j B (η 1 * (η 0)⁻¹) := by
  have hrel := sum_Dm p j h l'
  rw [Fin.sum_univ_four] at hrel
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_mem (hΔ l) (inv_mem (hΔ 0)),
    -Dm r1 r2 0 l', -Dm r1 r2 1 l', Dm r1 r2 l l', ?_, ?_, hsm _ _ ?_, ?_, ?_⟩
  · have hinv : (η 0 : ZMod (p ^ j)) * ((η 0)⁻¹ : (ZMod (p ^ j))ˣ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp only [Units.val_mul]
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h33 : Dm r1 r2 3 3 = 0 := by simp [Dm]
      rw [h33] at hrel
      push_cast at hrel ⊢
      linear_combination (((η 0)⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * hrel -
        ((Dm r1 r2 0 3 : ℤ) : ZMod (p ^ j)) * hinv
    · have h22 : Dm r1 r2 2 2 = 0 := by simp [Dm]
      rw [h22] at hrel
      push_cast at hrel ⊢
      linear_combination (((η 0)⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * hrel -
        ((Dm r1 r2 0 2 : ℤ) : ZMod (p ^ j)) * hinv
  · exact abs_pos.mpr (hnz _ _ (by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))
  · rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rw [Int.cast_neg, abs_neg]; exact hsm _ _ (by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  · rw [Int.cast_neg, abs_neg]; exact hsm _ _ (by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

/-- **(bad count)** if every `SpanSet(x)`, `x ∈ Δ`, has at most `Cs` elements, at most
`(p-1)² Cs²` tuples have `η_2/η_0, η_3/η_0 ∈ SpanSet(η_1/η_0)` -/
lemma bad_count (B Cs : ℝ) (hCs : 0 ≤ Cs) (hj : 2 ≤ j)
    (hS : ∀ x ∈ Delta p j, ((SpanSet p j B x).card : ℝ) ≤ Cs) :
    (((T4 p j).filter (fun η => η 2 * (η 0)⁻¹ ∈ SpanSet p j B (η 1 * (η 0)⁻¹) ∧
      η 3 * (η 0)⁻¹ ∈ SpanSet p j B (η 1 * (η 0)⁻¹))).card : ℝ) ≤ ((p : ℝ) - 1) ^ 2 * Cs ^ 2 := by
  rw [card_filter_T4, sum_T4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have hΔ : ∀ a ∈ Ds p j, a ∈ Delta p j := fun a h => by simpa [Ds] using h
  have hinner : ∀ a ∈ Ds p j, ∀ b ∈ Ds p j,
      (∑ c ∈ Ds p j, if c * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0) ≤ Cs := by
    intro a ha b hb
    rw [Finset.sum_boole]
    refine le_trans ?_ (hS _ (mul_mem (hΔ b hb) (inv_mem (hΔ a ha))))
    exact_mod_cast Finset.card_le_card_of_injOn (fun c => c * a⁻¹)
      (fun c hc => (Finset.mem_filter.mp hc).2) (fun c _ c' _ h => mul_right_cancel h)
  have e : ∀ a b c d : (ZMod (p ^ j))ˣ,
      (if c * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) ∧ d * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0)
        = (if c * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0) *
          (if d * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0) := by
    intro a b c d; split_ifs <;> simp_all
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul]
  have h0 : ∀ a b, 0 ≤ ∑ c ∈ Ds p j, if c * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0 :=
    fun a b => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc ∑ a ∈ Ds p j, ∑ b ∈ Ds p j,
        (∑ c ∈ Ds p j, if c * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0) *
          (∑ d ∈ Ds p j, if d * a⁻¹ ∈ SpanSet p j B (b * a⁻¹) then (1 : ℝ) else 0)
      ≤ ∑ _a ∈ Ds p j, ∑ _b ∈ Ds p j, Cs * Cs :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          mul_le_mul (hinner a ha b hb) (hinner a ha b hb) (h0 a b) hCs
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_Ds p j (by omega)]
        ring

/-- **(fourth moment)** `Σ_{a ≤ X} |λ_f(a)|⁴ ≤ C₁⁴ X (1 + log X)^{255}` from `|λ_f(a)| ≤ C₁ d(a)²` -/
lemma lam_fourth_sum {M : ℕ} [NeZero M] (F : Newform M 2) (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hlam : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2) (X : ℝ) (hX : 1 ≤ X) :
    ∑ a ∈ Finset.Icc 1 ⌊X⌋₊, ‖lam F a‖ ^ 4 ≤ C₁ ^ 4 * (X * (1 + Real.log X) ^ 255) := by
  have hI : Finset.Icc 1 ⌊X⌋₊ = Finset.Ioc 0 ⌊X⌋₊ := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]
  have hz := ArithmeticFunction.sum_Ioc_zeta_pow_le_mul_one_add_log_pow (2 ^ 8) hX
  have hpt : ∀ a ∈ Finset.Ioc 0 ⌊X⌋₊, ‖lam F a‖ ^ 4 ≤
      C₁ ^ 4 * (((ArithmeticFunction.zeta ^ 2 ^ 8 : ArithmeticFunction ℕ) a : ℕ) : ℝ) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Ioc.mp ha).1
    have h1 : ‖lam F a‖ ^ 4 ≤ (C₁ * (a.divisors.card : ℝ) ^ 2) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (hlam a ha1) 4
    have h2 : ((a.divisors.card : ℝ) ^ 8) ≤
        (((ArithmeticFunction.zeta ^ 2 ^ 8 : ArithmeticFunction ℕ) a : ℕ) : ℝ) := by
      exact_mod_cast ArithmeticFunction.card_divisors_pow_le_zeta_pow 8 (by omega)
    calc ‖lam F a‖ ^ 4 ≤ (C₁ * (a.divisors.card : ℝ) ^ 2) ^ 4 := h1
      _ = C₁ ^ 4 * (a.divisors.card : ℝ) ^ 8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ∑ a ∈ Finset.Ioc 0 ⌊X⌋₊, ‖lam F a‖ ^ 4
      ≤ ∑ a ∈ Finset.Ioc 0 ⌊X⌋₊, C₁ ^ 4 *
          (((ArithmeticFunction.zeta ^ 2 ^ 8 : ArithmeticFunction ℕ) a : ℕ) : ℝ) :=
        Finset.sum_le_sum hpt
    _ = C₁ ^ 4 * ∑ a ∈ Finset.Ioc 0 ⌊X⌋₊,
          (((ArithmeticFunction.zeta ^ 2 ^ 8 : ArithmeticFunction ℕ) a : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ C₁ ^ 4 * (X * (1 + Real.log X) ^ (2 ^ 8 - 1)) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by norm_num

/-- the projection to the coordinates `(i, l)` -/
def proj (i l : Fin 4) (x : Fin 4 → ℤ) : ℤ × ℤ := (x i, x l)

/-- the solutions in the dyadic box `κ` -/
noncomputable def SolB (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) (κ : Fin 4 → ℕ) :
    Finset (Fin 4 → ℕ) :=
  (Sol p j β η).filter (fun n => ∀ k, Nat.log 2 (n k) = κ k)

lemma box_bounds {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {κ : Fin 4 → ℕ} {n : Fin 4 → ℕ}
    (hn : n ∈ SolB p j β η κ) (k : Fin 4) : 2 ^ (κ k) ≤ n k ∧ n k < 2 ^ (κ k + 1) := by
  obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hn
  have h1 := (Sol_bound p j hs k).1
  rw [← hk k]
  exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩

lemma minor_comb (r1 r2 : Fin 4 → ℤ) (a b c d : ℤ) (i l : Fin 4) :
    (a • r1 + b • r2) i * (c • r1 + d • r2) l - (a • r1 + b • r2) l * (c • r1 + d • r2) i =
      (a * d - b * c) * Dm r1 r2 i l := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Dm]; ring

/-- **(box count)** in a box spanned by two independent solutions, the solutions number at most
`C · U_i U_l / |D_il|` (second assertion of `lattice_count`) -/
lemma box_count (Clc : ℝ) (hLC : ∀ Λ : AddSubgroup (ℤ × ℤ), Λ.FiniteIndex → ∀ y₁ y₂ U₁ U₂ : ℝ,
      0 ≤ U₁ → 0 ≤ U₂ → ((∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
        |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) →
          (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ Clc * (U₁ * U₂ / Λ.index)))
    {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ} (h : PB p j β η r1 r2)
    (i l : Fin 4) (hD : Dm r1 r2 i l ≠ 0) (κ : Fin 4 → ℕ) {n' m' : Fin 4 → ℕ}
    (hn' : n' ∈ Sol p j β η) (hm' : m' ∈ Sol p j β η)
    (hbn : ∀ k, n' k < 2 ^ (κ k + 1)) (hbm : ∀ k, m' k < 2 ^ (κ k + 1)) {i0 l0 : Fin 4}
    (hdet0 : (n' i0 : ℤ) * m' l0 - n' l0 * m' i0 ≠ 0) :
    ((SolB p j β η κ).card : ℝ) ≤
      Clc * ((2 : ℝ) ^ (κ i) * (2 : ℝ) ^ (κ l) / |((Dm r1 r2 i l : ℤ) : ℝ)|) := by
  set Λ := AddSubgroup.zmultiples (proj i l r1) ⊔ AddSubgroup.zmultiples (proj i l r2)
  have hspan : ∀ x ∈ Λ, ∃ a b : ℤ, x = a • proj i l r1 + b • proj i l r2 := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact ⟨a, b, rfl⟩
  have hdet2 : LatAux.det2 (proj i l r1) (proj i l r2) = Dm r1 r2 i l := by
    simp [LatAux.det2, proj, Dm]
  have hidx : Λ.index = (Dm r1 r2 i l).natAbs := by
    rw [← hdet2]
    exact index_of_pair Λ _ _ (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _))
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)) (by rw [hdet2]; exact hD) hspan
  have hfin : Λ.FiniteIndex := ⟨by rw [hidx]; exact Int.natAbs_ne_zero.mpr hD⟩
  have hmemΛ : ∀ x ∈ Sol p j β η, proj i l (toZ x) ∈ Λ := by
    intro x hx
    obtain ⟨a, b, hab⟩ := h.2.2 x hx
    rw [hab]
    exact Λ.add_mem (Λ.zsmul_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)) a)
      (Λ.zsmul_mem (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)) b)
  -- injectivity of the projection on the solutions
  have hinj : Set.InjOn (fun x => proj i l (toZ x)) (Sol p j β η : Set (Fin 4 → ℕ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    obtain ⟨a, b, hab⟩ := h.2.2 x hx
    obtain ⟨c, d, hcd⟩ := h.2.2 y hy
    simp only [proj, hab, hcd, Prod.mk.injEq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxy
    obtain ⟨e1, e2⟩ := hxy
    have hac : (a - c) * Dm r1 r2 i l = 0 := by unfold Dm; linear_combination r2 l * e1 - r2 i * e2
    have hbd : (b - d) * Dm r1 r2 i l = 0 := by unfold Dm; linear_combination r1 i * e2 - r1 l * e1
    have ha : a = c := by have := (mul_eq_zero.mp hac).resolve_right hD; omega
    have hb : b = d := by have := (mul_eq_zero.mp hbd).resolve_right hD; omega
    funext k
    have := congrFun hab k
    have := congrFun hcd k
    simp only [toZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    have : (x k : ℤ) = y k := by rw [‹(x k : ℤ) = _›, ‹(y k : ℤ) = _›, ha, hb]
    exact_mod_cast this
  -- the two independent box vectors
  obtain ⟨a1, b1, e1⟩ := h.2.2 n' hn'
  obtain ⟨a2, b2, e2⟩ := h.2.2 m' hm'
  have hcoef : a1 * b2 - b1 * a2 ≠ 0 := by
    intro h0
    apply hdet0
    have := minor_comb r1 r2 a1 b1 a2 b2 i0 l0
    rw [← e1, ← e2, h0, zero_mul] at this
    simpa [toZ] using this
  have hvw : (proj i l (toZ n')).1 * (proj i l (toZ m')).2 -
      (proj i l (toZ n')).2 * (proj i l (toZ m')).1 ≠ 0 := by
    have := minor_comb r1 r2 a1 b1 a2 b2 i l
    rw [← e1, ← e2] at this
    simp only [proj]
    rw [this]
    exact mul_ne_zero hcoef hD
  have hU : ∀ k, (0 : ℝ) ≤ (2 : ℝ) ^ (κ k) := fun k => by positivity
  have hbox : ∀ (x : Fin 4 → ℕ), (∀ k, x k < 2 ^ (κ k + 1)) → ∀ k,
      |((toZ x k : ℤ) : ℝ)| ≤ 2 * (2 : ℝ) ^ (κ k) := by
    intro x hx k
    simp only [toZ, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have : (x k : ℝ) < (2 : ℝ) ^ (κ k + 1) := by exact_mod_cast hx k
    rw [pow_succ] at this; linarith
  have hrect := hLC Λ hfin (2 ^ (κ i)) (2 ^ (κ l)) (2 ^ (κ i)) (2 ^ (κ l)) (hU i) (hU l)
    ⟨_, hmemΛ n' hn', _, hmemΛ m' hm', hvw, hbox n' hbn i, hbox n' hbn l, hbox m' hbm i,
      hbox m' hbm l⟩
  rw [hidx, Nat.cast_natAbs, Int.cast_abs] at hrect
  refine le_trans ?_ hrect
  -- the solutions of the box inject into the rectangle
  have hsub : ((SolB p j β η κ).image (fun x => proj i l (toZ x)) : Set (ℤ × ℤ)) ⊆
      LatAux.Aset Λ (2 ^ (κ i)) (2 ^ (κ l)) (2 ^ (κ i)) (2 ^ (κ l)) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hxs := (Finset.mem_filter.mp hx).1
    have bi := box_bounds p j hx i
    have bl := box_bounds p j hx l
    refine ⟨hmemΛ x hxs, ?_, ?_, ?_, ?_⟩ <;> simp only [proj, toZ, Int.cast_natCast]
    · exact_mod_cast bi.1
    · have : (x i : ℝ) < (2 : ℝ) ^ (κ i + 1) := by exact_mod_cast bi.2
      rw [pow_succ] at this; linarith
    · exact_mod_cast bl.1
    · have : (x l : ℝ) < (2 : ℝ) ^ (κ l + 1) := by exact_mod_cast bl.2
      rw [pow_succ] at this; linarith
  have hcard : (SolB p j β η κ).card =
      ((SolB p j β η κ).image (fun x => proj i l (toZ x))).card :=
    (Finset.card_image_of_injOn (hinj.mono fun x hx => (Finset.mem_filter.mp hx).1)).symm
  have := Set.ncard_le_ncard hsub (LatAux.Aset_finite Λ _ _ _ _)
  rw [Set.ncard_coe_finset, ← hcard] at this
  exact_mod_cast this

lemma prod_fin4_part {γ : Type*} [CommMonoid γ] (g : Fin 4 → γ) (i l m r : Fin 4) (h1 : i ≠ l)
    (h2 : i ≠ m) (h3 : i ≠ r) (h4 : l ≠ m) (h5 : l ≠ r) (h6 : m ≠ r) :
    ∏ k, g k = (g i * g l) * (g m * g r) := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {i, l, m, r} := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin4_cover i l m r k h1 h2 h3 h4 h5 h6
  rw [huniv, Finset.prod_insert (by simp [h1, h2, h3]), Finset.prod_insert (by simp [h4, h5]),
    Finset.prod_pair h6]
  simp only [mul_assoc]

lemma proj_injOn {β : ℝ} {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ}
    (h : PB p j β η r1 r2) (i l : Fin 4) (hD : Dm r1 r2 i l ≠ 0) :
    Set.InjOn (fun x : Fin 4 → ℕ => (x i, x l)) (Sol p j β η : Set (Fin 4 → ℕ)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  obtain ⟨a, b, hab⟩ := h.2.2 x hx
  obtain ⟨c, d, hcd⟩ := h.2.2 y hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨e1, e2⟩ := hxy
  have f1 := congrFun hab i; have f2 := congrFun hab l
  have g1 := congrFun hcd i; have g2 := congrFun hcd l
  simp only [toZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at f1 f2 g1 g2
  have e1' : (x i : ℤ) = y i := by exact_mod_cast e1
  have e2' : (x l : ℤ) = y l := by exact_mod_cast e2
  have hac : (a - c) * Dm r1 r2 i l = 0 := by
    unfold Dm; linear_combination r2 l * (f1.symm.trans (e1'.trans g1)) -
      r2 i * (f2.symm.trans (e2'.trans g2))
  have hbd : (b - d) * Dm r1 r2 i l = 0 := by
    unfold Dm; linear_combination r1 i * (f2.symm.trans (e2'.trans g2)) -
      r1 l * (f1.symm.trans (e1'.trans g1))
  have ha : a = c := by have := (mul_eq_zero.mp hac).resolve_right hD; omega
  have hb : b = d := by have := (mul_eq_zero.mp hbd).resolve_right hD; omega
  funext k
  have u := congrFun hab k
  have v := congrFun hcd k
  simp only [toZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at u v
  have : (x k : ℤ) = y k := by rw [u, v, ha, hb]
  exact_mod_cast this

/-- the sum of `|λ(n_i)|⁴ |λ(n_l)|⁴` over the box solutions, by injectivity of `(n_i, n_l)` -/
lemma sum_pair_fourth {M : ℕ} [NeZero M] (F : Newform M 2) {β : ℝ}
    {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ} (h : PB p j β η r1 r2) (i l : Fin 4)
    (hD : Dm r1 r2 i l ≠ 0) (κ : Fin 4 → ℕ) :
    ∑ n ∈ SolB p j β η κ, (‖lam F (n i)‖ ^ 2 * ‖lam F (n l)‖ ^ 2) ^ 2 ≤
      (∑ a ∈ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ i)⌋₊, ‖lam F a‖ ^ 4) *
        (∑ b ∈ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ l)⌋₊, ‖lam F b‖ ^ 4) := by
  have hinj : Set.InjOn (fun x : Fin 4 → ℕ => (x i, x l)) (SolB p j β η κ : Set (Fin 4 → ℕ)) :=
    (proj_injOn p j h i l hD).mono (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
  have hmem : ∀ x ∈ SolB p j β η κ, (x i, x l) ∈
      Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ i)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ l)⌋₊ := by
    intro x hx
    have hs := (Finset.mem_filter.mp hx).1
    have bi := box_bounds p j hx i
    have bl := box_bounds p j hx l
    have si := (Sol_bound p j hs i).1
    have sl := (Sol_bound p j hs l).1
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨si, Nat.le_floor ?_⟩,
      Finset.mem_Icc.mpr ⟨sl, Nat.le_floor ?_⟩⟩
    · have : (x i : ℝ) < (2 : ℝ) ^ (κ i + 1) := by exact_mod_cast bi.2
      rw [pow_succ] at this; linarith
    · have : (x l : ℝ) < (2 : ℝ) ^ (κ l + 1) := by exact_mod_cast bl.2
      rw [pow_succ] at this; linarith
  have hsub : (SolB p j β η κ).image (fun x : Fin 4 → ℕ => (x i, x l)) ⊆
      Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ i)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ l)⌋₊ := by
    intro ab hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hab
    exact hmem x hx
  calc ∑ n ∈ SolB p j β η κ, (‖lam F (n i)‖ ^ 2 * ‖lam F (n l)‖ ^ 2) ^ 2
      = ∑ ab ∈ (SolB p j β η κ).image (fun x : Fin 4 → ℕ => (x i, x l)),
          (‖lam F ab.1‖ ^ 2 * ‖lam F ab.2‖ ^ 2) ^ 2 :=
        (Finset.sum_image (f := fun ab : ℕ × ℕ => (‖lam F ab.1‖ ^ 2 * ‖lam F ab.2‖ ^ 2) ^ 2)
          (fun x hx y hy hxy => hinj hx hy hxy)).symm
    _ ≤ ∑ ab ∈ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ i)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ l)⌋₊,
          (‖lam F ab.1‖ ^ 2 * ‖lam F ab.2‖ ^ 2) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = _ := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        exact Finset.sum_congr rfl fun ab _ => by ring

set_option maxHeartbeats 1000000 in
/-- **(good plane, one box)** two Cauchy–Schwarz steps with the counts and the fourth moment:
`W⁴ ≤ 16 C² C₁¹⁶ (1 + log 2Z)^{1020} / (|D_il| |D_mr|)` -/
lemma good_box_bound {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (hw : IsCutoff w) (β : ℝ)
    (C₁ Clc : ℝ) (hC₁ : 0 ≤ C₁) (hClc : 0 ≤ Clc)
    (hlam : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2)
    {η : Fin 4 → (ZMod (p ^ j))ˣ} {r1 r2 : Fin 4 → ℤ} (h : PB p j β η r1 r2)
    (i l m r : Fin 4) (h1 : i ≠ l) (h2 : i ≠ m) (h3 : i ≠ r) (h4 : l ≠ m) (h5 : l ≠ r) (h6 : m ≠ r)
    (hDil : Dm r1 r2 i l ≠ 0) (hDmr : Dm r1 r2 m r ≠ 0) (κ : Fin 4 → ℕ)
    (cil : ((SolB p j β η κ).card : ℝ) ≤
      Clc * ((2 : ℝ) ^ (κ i) * (2 : ℝ) ^ (κ l) / |((Dm r1 r2 i l : ℤ) : ℝ)|))
    (cmr : ((SolB p j β η κ).card : ℝ) ≤
      Clc * ((2 : ℝ) ^ (κ m) * (2 : ℝ) ^ (κ r) / |((Dm r1 r2 m r : ℤ) : ℝ)|)) :
    (∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖) ^ 4 ≤
      16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 /
        (|((Dm r1 r2 i l : ℤ) : ℝ)| * |((Dm r1 r2 m r : ℤ) : ℝ)|) := by
  set D1 := |((Dm r1 r2 i l : ℤ) : ℝ)|
  set D2 := |((Dm r1 r2 m r : ℤ) : ℝ)|
  have hD1 : 0 < D1 := abs_pos.mpr (by exact_mod_cast hDil)
  have hD2 : 0 < D2 := abs_pos.mpr (by exact_mod_cast hDmr)
  rcases (SolB p j β η κ).eq_empty_or_nonempty with he | ⟨n₀, hn₀⟩
  · rw [he, Finset.sum_empty, zero_pow (by norm_num)]; positivity
  set U : Fin 4 → ℝ := fun k => (2 : ℝ) ^ (κ k)
  have hU0 : ∀ k, 0 < U k := fun k => by positivity
  have hUZ : ∀ k, 2 * U k ≤ 2 * Zpar p β := by
    intro k
    have b := box_bounds p j hn₀ k
    have s := (Sol_bound p j (Finset.mem_filter.mp hn₀).1 k).2
    have : U k ≤ Zpar p β := by
      calc U k = ((2 ^ (κ k) : ℕ) : ℝ) := by simp [U]
        _ ≤ (n₀ k : ℝ) := by exact_mod_cast b.1
        _ ≤ (⌊Zpar p β⌋₊ : ℝ) := by exact_mod_cast s
        _ ≤ Zpar p β := Nat.floor_le (Real.exp_pos _).le
    linarith
  set L' := (1 + Real.log (2 * Zpar p β)) ^ 255 with hL'def
  have hL'1 : 1 ≤ L' := by
    have : 0 ≤ Real.log (2 * Zpar p β) := Real.log_nonneg (by
      have := Real.one_le_exp (show 0 ≤ (p : ℝ) ^ β by positivity); unfold Zpar; linarith)
    exact one_le_pow₀ (by linarith)
  -- (e) the fourth moments
  have hM : ∀ k, ∑ a ∈ Finset.Icc 1 ⌊(2 : ℝ) * 2 ^ (κ k)⌋₊, ‖lam F a‖ ^ 4 ≤
      C₁ ^ 4 * (2 * U k) * L' := by
    intro k
    have h2U : (1 : ℝ) ≤ 2 * U k := by
      have : (1 : ℝ) ≤ U k := one_le_pow₀ (by norm_num); linarith
    have hlog0 : 0 ≤ 1 + Real.log (2 * U k) := by
      have := Real.log_nonneg h2U; linarith only [this]
    have hlogle : 1 + Real.log (2 * U k) ≤ 1 + Real.log (2 * Zpar p β) := by
      have := Real.log_le_log (by linarith only [h2U]) (hUZ k); linarith only [this]
    have hpow : (1 + Real.log (2 * U k)) ^ 255 ≤ L' := pow_le_pow_left₀ hlog0 hlogle 255
    have := lam_fourth_sum F C₁ hC₁ hlam (2 * U k) h2U
    calc _ ≤ C₁ ^ 4 * (2 * U k * (1 + Real.log (2 * U k)) ^ 255) := this
      _ ≤ C₁ ^ 4 * (2 * U k * L') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by linarith only [h2U]))
            (by positivity)
      _ = C₁ ^ 4 * (2 * U k) * L' := by ring
  -- the sums
  set W := ∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖
  set T := ∑ n ∈ SolB p j β η κ, ∏ k, ‖lam F (n k)‖
  set N := ((SolB p j β η κ).card : ℝ)
  set S := ∏ k, Real.sqrt (U k)
  have hS2 : S ^ 2 = ∏ k, U k := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun k _ => Real.sq_sqrt (hU0 k).le
  have hS0 : 0 < S := Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (hU0 k)
  -- (a) `W S ≤ T`
  have ha : W * S ≤ T := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
    have hnk := box_bounds p j hn k
    have hUn : U k ≤ n k := by simp only [U]; exact_mod_cast hnk.1
    have hn1 : (0 : ℝ) < n k := lt_of_lt_of_le (hU0 k) hUn
    have hc := norm_cc_le F w p β hw (n k)
    calc ‖cc F w p β (n k)‖ * Real.sqrt (U k) ≤ ‖lam F (n k)‖ / Real.sqrt (n k) * Real.sqrt (n k) :=
          mul_le_mul hc (Real.sqrt_le_sqrt hUn) (Real.sqrt_nonneg _) (by positivity)
      _ = ‖lam F (n k)‖ := div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn1).ne'
  clear_value L'
  -- (b) `T² ≤ N Q₂`
  set Q2 := ∑ n ∈ SolB p j β η κ, ∏ k, ‖lam F (n k)‖ ^ 2
  have hb : T ^ 2 ≤ N * Q2 := by
    have := sq_sum_le_card_mul_sum_sq (s := SolB p j β η κ) (f := fun n => ∏ k, ‖lam F (n k)‖)
    simp only [← Finset.prod_pow] at this
    exact this
  -- (c) `Q₂² ≤ (Σ A²)(Σ B²)`
  set A : (Fin 4 → ℕ) → ℝ := fun n => ‖lam F (n i)‖ ^ 2 * ‖lam F (n l)‖ ^ 2
  set B' : (Fin 4 → ℕ) → ℝ := fun n => ‖lam F (n m)‖ ^ 2 * ‖lam F (n r)‖ ^ 2
  have hQ : Q2 = ∑ n ∈ SolB p j β η κ, A n * B' n :=
    Finset.sum_congr rfl fun n _ => prod_fin4_part (fun k => ‖lam F (n k)‖ ^ 2) i l m r h1 h2 h3 h4 h5 h6
  have hc : Q2 ^ 2 ≤ (∑ n ∈ SolB p j β η κ, A n ^ 2) * (∑ n ∈ SolB p j β η κ, B' n ^ 2) := by
    rw [hQ]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- (d) the two projected sums
  have hdA := sum_pair_fourth p j F h i l hDil κ
  have hdB := sum_pair_fourth p j F h m r hDmr κ
  have hA : (∑ n ∈ SolB p j β η κ, A n ^ 2) ≤ (C₁ ^ 4 * (2 * U i) * L') * (C₁ ^ 4 * (2 * U l) * L') :=
    hdA.trans (mul_le_mul (hM i) (hM l) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
  have hB : (∑ n ∈ SolB p j β η κ, B' n ^ 2) ≤ (C₁ ^ 4 * (2 * U m) * L') * (C₁ ^ 4 * (2 * U r) * L') :=
    hdB.trans (mul_le_mul (hM m) (hM r) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
  -- (f) the count squared
  have hP : ∏ k, U k = (U i * U l) * (U m * U r) := prod_fin4_part U i l m r h1 h2 h3 h4 h5 h6
  have hN0 : 0 ≤ N := by positivity
  have hf : N ^ 2 ≤ Clc ^ 2 * (∏ k, U k) / (D1 * D2) := by
    rw [hP, sq]
    calc N * N ≤ (Clc * (U i * U l / D1)) * (Clc * (U m * U r / D2)) :=
          mul_le_mul cil cmr hN0 (le_trans hN0 cil)
      _ = _ := by field_simp
  -- combine
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hQ0 : 0 ≤ Q2 := Finset.sum_nonneg fun _ _ => by positivity
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  have hstep : (W * S) ^ 4 ≤ N ^ 2 * Q2 ^ 2 := by
    calc (W * S) ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (by positivity) ha 4
      _ = (T ^ 2) ^ 2 := by ring
      _ ≤ (N * Q2) ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
      _ = N ^ 2 * Q2 ^ 2 := by ring
  have hQQ : Q2 ^ 2 ≤ C₁ ^ 16 * 16 * (∏ k, U k) * L' ^ 4 := by
    refine hc.trans ((mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => by positivity)
      (by positivity)).trans (le_of_eq ?_))
    rw [hP]; ring
  have hfinal : (W * S) ^ 4 ≤ Clc ^ 2 * (∏ k, U k) / (D1 * D2) * (C₁ ^ 16 * 16 * (∏ k, U k) * L' ^ 4) :=
    hstep.trans (mul_le_mul hf hQQ (by positivity) (by positivity))
  have hPpos : 0 < ∏ k, U k := Finset.prod_pos fun k _ => hU0 k
  have hWS : (W * S) ^ 4 = W ^ 4 * (∏ k, U k) ^ 2 := by rw [mul_pow, ← hS2]; ring
  rw [hWS] at hfinal
  have hL4 : L' ^ 4 = (1 + Real.log (2 * Zpar p β)) ^ 1020 := by rw [hL'def, ← pow_mul]
  rw [hL4] at hfinal
  rw [le_div_iff₀ (by positivity)]
  have e : Clc ^ 2 * (∏ k, U k) / (D1 * D2) *
      (C₁ ^ 16 * 16 * (∏ k, U k) * (1 + Real.log (2 * Zpar p β)) ^ 1020) =
      (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020) / (D1 * D2) * (∏ k, U k) ^ 2 := by
    field_simp
  rw [e] at hfinal
  have := le_of_mul_le_mul_right hfinal (by positivity)
  rw [le_div_iff₀ (by positivity)] at this
  exact this

/-- the tuple has two non-proportional solutions -/
def PL (β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) : Prop :=
  ∃ n ∈ Sol p j β η, ∃ m ∈ Sol p j β η, ∃ i0 l0 : Fin 4, (n i0 : ℤ) * m l0 - n l0 * m i0 ≠ 0

/-- the bad planes -/
def Bad (B β : ℝ) (η : Fin 4 → (ZMod (p ^ j))ˣ) : Prop :=
  PL p j β η ∧ ∃ r1 r2 : Fin 4 → ℤ, PB p j β η r1 r2 ∧ ¬ GoodPart p B r1 r2

/-- **(one box)** without three independent solutions and outside the bad planes, every box costs
at most the line bound plus the good-plane bound -/
lemma box_bound {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (hw : IsCutoff w) (β : ℝ)
    (hβ : 0 < β) (B C₁ Clc Ccc : ℝ) (hC₁ : 0 ≤ C₁) (hClc : 0 ≤ Clc) (hCcc : 0 ≤ Ccc)
    (hlam : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2)
    (hcc : ∀ n : ℕ, 1 ≤ n → ‖cc F w p β n‖ ≤ Ccc * (n : ℝ) ^ (-(3 / 8 : ℝ)))
    (hLC : ∀ Λ : AddSubgroup (ℤ × ℤ), Λ.FiniteIndex → ∀ y₁ y₂ U₁ U₂ : ℝ,
      0 ≤ U₁ → 0 ≤ U₂ → ((∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
        |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) →
          (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ Clc * (U₁ * U₂ / Λ.index)))
    (η : Fin 4 → (ZMod (p ^ j))ˣ) (hD3 : ¬ D3 p j β η) (hBad : ¬ Bad p j B β η)
    (κ : Fin 4 → ℕ) :
    ∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖ ≤
      Ccc ^ 4 * zeta98 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) +
        (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B) ^ (1 / 4 : ℝ) := by
  have hW0 : 0 ≤ ∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hA0 : 0 ≤ Ccc ^ 4 * zeta98 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) := by
    have : 0 ≤ zeta98 := tsum_nonneg fun t => by positivity
    have : 0 < Ypar p β / 2 := by have := Ypar_pos p β; linarith
    positivity
  have hG0 : 0 ≤ (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B) ^
      (1 / 4 : ℝ) := by
    apply Real.rpow_nonneg
    have : 0 ≤ Real.log (2 * Zpar p β) := Real.log_nonneg (by
      have := Real.one_le_exp (show 0 ≤ (p : ℝ) ^ β by positivity); unfold Zpar; linarith)
    positivity
  set S' := (Sol p j β η).filter (fun n => ∀ k, n k < 2 ^ (κ k + 1))
  by_cases hline : ∀ n ∈ S', ∀ m ∈ S', ∀ a b : Fin 4, n a * m b = n b * m a
  · -- the line case
    have hsub : SolB p j β η κ ⊆ S' := fun n hn => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hn).1, fun k => (box_bounds p j hn k).2⟩
    have hY : 0 < Ypar p β / 2 := by have := Ypar_pos p β; linarith
    have hl := line_sum (SolB p j β η κ)
      (fun n hn k => (Sol_bound p j (Finset.mem_filter.mp hn).1 k).1)
      (fun n hn m hm => hline n (hsub hn) m (hsub hm))
      (fun n => ∏ k, ‖cc F w p β (n k)‖) (Ccc ^ 4) (Ypar p β / 2) hY (by positivity)
      (fun n hn => by
        rw [show Ccc ^ 4 * ∏ k, ((n k : ℝ)) ^ (-(3 / 8 : ℝ)) =
          ∏ k, (Ccc * ((n k : ℝ)) ^ (-(3 / 8 : ℝ))) by rw [Finset.prod_mul_distrib]; simp]
        exact Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ =>
          hcc (n k) (Sol_bound p j (Finset.mem_filter.mp hn).1 k).1)
      (fun n hn h0 => by
        rw [Fin.prod_univ_four, cc_eq_zero F w p β hβ hw (n 0) h0]; simp)
    exact hl.trans (le_add_of_nonneg_right hG0)
  · -- the plane case
    push Not at hline
    obtain ⟨n', hn', m', hm', i0, l0, hne⟩ := hline
    have hn's := (Finset.mem_filter.mp hn').1
    have hm's := (Finset.mem_filter.mp hm').1
    have hdet0 : (n' i0 : ℤ) * m' l0 - n' l0 * m' i0 ≠ 0 := by
      intro h0; apply hne; have : ((n' i0 * m' l0 : ℕ) : ℤ) = ((n' l0 * m' i0 : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    obtain ⟨r1, r2, hPB⟩ := exists_PB p j β η hD3 hn's hm's i0 l0 hdet0
    have hgood : GoodPart p B r1 r2 := by
      by_contra hg
      exact hBad ⟨⟨n', hn's, m', hm's, i0, l0, hdet0⟩, r1, r2, hPB, hg⟩
    obtain ⟨i, l, m, r, h1, h2, h3, h4, h5, h6, hDil, hDmr, hbig⟩ := hgood
    have hbn := fun k => (Finset.mem_filter.mp hn').2 k
    have hbm := fun k => (Finset.mem_filter.mp hm').2 k
    have cil := box_count p j Clc hLC hPB i l hDil κ hn's hm's hbn hbm hdet0
    have cmr := box_count p j Clc hLC hPB m r hDmr κ hn's hm's hbn hbm hdet0
    have hg := good_box_bound p j F w hw β C₁ Clc hC₁ hClc hlam hPB i l m r h1 h2 h3 h4 h5 h6
      hDil hDmr κ cil cmr
    -- `|D_il| > p^B`, `|D_mr| ≥ 1`
    have hDmr1 : (1 : ℝ) ≤ |((Dm r1 r2 m r : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hDmr
    have hpB : 0 < (p : ℝ) ^ B := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    have hK0 : 0 ≤ 16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 := by
      have : 0 ≤ Real.log (2 * Zpar p β) := Real.log_nonneg (by
        have := Real.one_le_exp (show 0 ≤ (p : ℝ) ^ β by positivity); unfold Zpar; linarith)
      positivity
    have hg' : (∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖) ^ 4 ≤
        16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B := by
      refine hg.trans (div_le_div_of_nonneg_left hK0 hpB ?_)
      calc (p : ℝ) ^ B ≤ |((Dm r1 r2 i l : ℤ) : ℝ)| * 1 := by rw [mul_one]; exact hbig.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hDmr1 (abs_nonneg _)
    have hroot : ∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖ ≤
        (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B) ^
          (1 / 4 : ℝ) := by
      calc ∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖
          = ((∑ n ∈ SolB p j β η κ, ∏ k, ‖cc F w p β (n k)‖) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hW0]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hg' (by norm_num)
    exact hroot.trans (le_add_of_nonneg_left hA0)

lemma tt_eq_Sol {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (β : ℝ)
    (η : Fin 4 → (ZMod (p ^ j))ˣ) :
    tt F w p j β η = ∑ n ∈ Sol p j β η, ∏ k, cc F w p β (n k) := by
  rw [tt_eq, Sol, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

/-- **(rest)** a tuple without three independent solutions and outside the bad planes:
`|t(η)| ≤ (#boxes) · (line bound + good-plane bound)` -/
lemma tuple_rest {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (hw : IsCutoff w) (β : ℝ)
    (hβ : 0 < β) (B C₁ Clc Ccc : ℝ) (hC₁ : 0 ≤ C₁) (hClc : 0 ≤ Clc) (hCcc : 0 ≤ Ccc)
    (hlam : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2)
    (hcc : ∀ n : ℕ, 1 ≤ n → ‖cc F w p β n‖ ≤ Ccc * (n : ℝ) ^ (-(3 / 8 : ℝ)))
    (hLC : ∀ Λ : AddSubgroup (ℤ × ℤ), Λ.FiniteIndex → ∀ y₁ y₂ U₁ U₂ : ℝ,
      0 ≤ U₁ → 0 ≤ U₂ → ((∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
        |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) →
          (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ Clc * (U₁ * U₂ / Λ.index)))
    (η : Fin 4 → (ZMod (p ^ j))ˣ) (hD3 : ¬ D3 p j β η) (hBad : ¬ Bad p j B β η) :
    ‖tt F w p j β η‖ ≤ ((Nat.log 2 ⌊Zpar p β⌋₊ + 1 : ℕ) : ℝ) ^ 4 *
      (Ccc ^ 4 * zeta98 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) +
        (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B) ^
          (1 / 4 : ℝ)) := by
  set E := Ccc ^ 4 * zeta98 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) +
    (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B) ^ (1 / 4 : ℝ)
  set Lz := Nat.log 2 ⌊Zpar p β⌋₊
  set Kset : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => Finset.range (Lz + 1))
  rw [tt_eq_Sol]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_prod]
  have hmaps : ∀ n ∈ Sol p j β η, (fun k => Nat.log 2 (n k)) ∈ Kset := by
    intro n hn
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact Nat.log_mono_right (Sol_bound p j hn k).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ κ ∈ Kset, ∑ n ∈ (Sol p j β η).filter (fun n => (fun k => Nat.log 2 (n k)) = κ),
      ∏ k, ‖cc F w p β (n k)‖ ≤ E := by
    intro κ _
    have e : (Sol p j β η).filter (fun n => (fun k => Nat.log 2 (n k)) = κ) = SolB p j β η κ := by
      unfold SolB
      exact Finset.filter_congr fun n _ => funext_iff
    rw [e]
    exact box_bound p j F w hw β hβ B C₁ Clc Ccc hC₁ hClc hCcc hlam hcc hLC η hD3 hBad κ
  calc ∑ κ ∈ Kset, ∑ n ∈ (Sol p j β η).filter (fun n => (fun k => Nat.log 2 (n k)) = κ),
        ∏ k, ‖cc F w p β (n k)‖ ≤ ∑ _κ ∈ Kset, E := Finset.sum_le_sum hfib
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
        simp [Kset]

end Up4C

namespace Up4D
open Up4A Up4B Up4C AsymAux

/-- `2 x^k ≤ exp(x^a)` for large `x` -/
lemma ev_exp_ge (a : ℝ) (k : ℕ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in Filter.atTop, 2 * x ^ k ≤ Real.exp (x ^ a) := by
  filter_upwards [ev_log_sq a ((k : ℝ) + 1) ha, Filter.eventually_ge_atTop 1] with x hx hx1
  have hl := Real.log_nonneg hx1
  have hx0 : 0 < x := by linarith
  have e : 2 * x ^ k = Real.exp (Real.log 2 + k * Real.log x) := by
    rw [Real.exp_add, Real.exp_log two_pos, ← Real.log_pow, Real.exp_log (pow_pos hx0 k)]
  rw [e, Real.exp_le_exp]
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg hk hl, sq_nonneg (Real.log x)]

lemma Lz_le (p : ℕ) [Fact p.Prime] (β : ℝ) :
    (Nat.log 2 ⌊Zpar p β⌋₊ : ℝ) ≤ 2 * (p : ℝ) ^ β := by
  have hZ1 : 1 ≤ Zpar p β := Real.one_le_exp (by positivity)
  have hfl : 1 ≤ ⌊Zpar p β⌋₊ := Nat.le_floor (by exact_mod_cast hZ1)
  have h1 : 2 ^ Nat.log 2 ⌊Zpar p β⌋₊ ≤ ⌊Zpar p β⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have h2 : (2 : ℝ) ^ Nat.log 2 ⌊Zpar p β⌋₊ ≤ Zpar p β :=
    le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
  have h3 : (Nat.log 2 ⌊Zpar p β⌋₊ : ℝ) * Real.log 2 ≤ (p : ℝ) ^ β := by
    rw [← log_Zpar, ← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h5 : (0 : ℝ) ≤ Nat.log 2 ⌊Zpar p β⌋₊ := Nat.cast_nonneg _
  nlinarith


/-- the tuples outside the counted classes cost at most `1` in total, for large `p` -/
lemma rest_small (β : ℝ) (hβ : 0 < β ∧ β < 1) (Ccc Clc C₁ : ℝ) (hCcc : 0 ≤ Ccc) (hClc : 0 ≤ Clc)
    (hC₁ : 0 ≤ C₁) :
    ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p →
      (p : ℝ) ^ 4 * (((Nat.log 2 ⌊Zpar p β⌋₊ + 1 : ℕ) : ℝ) ^ 4 *
        (Ccc ^ 4 * zeta98 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) +
          (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ (2000 : ℝ)) ^
            (1 / 4 : ℝ))) ≤ 1 := by
  set A1 := Ccc ^ 4 * zeta98
  have hz0 : 0 ≤ zeta98 := tsum_nonneg fun t => by positivity
  have hA1 : 0 ≤ A1 := by positivity
  set K' := 16 * Clc ^ 2 * C₁ ^ 16 * (3 : ℝ) ^ 1020
  have hK' : 0 ≤ K' := by positivity
  obtain ⟨N, hN⟩ := ev_nat ((Filter.eventually_ge_atTop (1 : ℝ)).and <|
    (ev_exp_ge (β / 2) 40 (by linarith [hβ.1])).and <|
    (ev_rpow_ge 7 (162 * A1) (by norm_num)).and <|
    (ev_rpow_ge 237 (162 * K' ^ (1 / 4 : ℝ)) (by norm_num)))
  refine ⟨N, fun p _ hp => ?_⟩
  obtain ⟨hx1, hexp, h7, h237⟩ := hN p hp
  set x : ℝ := (p : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  -- the number of boxes
  have hxβ : x ^ β ≤ x := by
    calc x ^ β ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hβ.2.le
      _ = x := Real.rpow_one x
  have hLz : (((Nat.log 2 ⌊Zpar p β⌋₊ + 1 : ℕ) : ℝ)) ^ 4 ≤ 81 * x ^ (4 : ℝ) := by
    have h := Lz_le p β
    push_cast
    have : (Nat.log 2 ⌊Zpar p β⌋₊ : ℝ) + 1 ≤ 3 * x := by linarith
    calc ((Nat.log 2 ⌊Zpar p β⌋₊ : ℝ) + 1) ^ 4 ≤ (3 * x) ^ 4 :=
          pow_le_pow_left₀ (by positivity) this 4
      _ = 81 * x ^ (4 : ℝ) := by
          rw [show x ^ (4 : ℝ) = x ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast x 4]; ring
  -- the line part
  have hY : x ^ (40 : ℝ) ≤ Ypar p β / 2 := by
    rw [show x ^ (40 : ℝ) = x ^ (40 : ℕ) by exact_mod_cast Real.rpow_natCast x 40]
    unfold Ypar; linarith
  have hYpow : (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) ≤ x ^ (-15 : ℝ) := by
    calc (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) ≤ (x ^ (40 : ℝ)) ^ (-(3 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hY (by norm_num)
      _ = x ^ (-15 : ℝ) := by rw [← Real.rpow_mul hx0.le]; norm_num
  -- the plane part
  have hlog : 1 + Real.log (2 * Zpar p β) ≤ 3 * x := by
    rw [Real.log_mul (by norm_num) (show Zpar p β ≠ 0 from (Real.exp_pos _).ne'), log_Zpar]
    have := Real.log_two_lt_d9
    linarith
  have hlog0 : 0 ≤ 1 + Real.log (2 * Zpar p β) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Zpar p β by
      have := Real.one_le_exp (show 0 ≤ (p : ℝ) ^ β by positivity); unfold Zpar; linarith)
    linarith
  have hinner : 16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / x ^ (2000 : ℝ) ≤
      K' * x ^ (-980 : ℝ) := by
    have h1 : (1 + Real.log (2 * Zpar p β)) ^ 1020 ≤ (3 * x) ^ 1020 := pow_le_pow_left₀ hlog0 hlog _
    have e : (3 * x) ^ 1020 / x ^ (2000 : ℝ) = (3 : ℝ) ^ 1020 * x ^ (-980 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast x 1020, mul_div_assoc, ← Real.rpow_sub hx0]; norm_num
    calc 16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / x ^ (2000 : ℝ)
        ≤ 16 * Clc ^ 2 * C₁ ^ 16 * (3 * x) ^ 1020 / x ^ (2000 : ℝ) := by gcongr
      _ = K' * x ^ (-980 : ℝ) := by rw [mul_div_assoc, e]; ring
  have hE2 : (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / x ^ (2000 : ℝ)) ^
      (1 / 4 : ℝ) ≤ K' ^ (1 / 4 : ℝ) * x ^ (-245 : ℝ) := by
    calc _ ≤ (K' * x ^ (-980 : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hinner (by norm_num)
      _ = K' ^ (1 / 4 : ℝ) * x ^ (-245 : ℝ) := by
          rw [Real.mul_rpow hK' (by positivity), ← Real.rpow_mul hx0.le]; norm_num
  -- combine
  have hx4 : x ^ 4 = x ^ (4 : ℝ) := (Real.rpow_natCast x 4).symm
  rw [hx4]
  have hE : A1 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) + (16 * Clc ^ 2 * C₁ ^ 16 *
      (1 + Real.log (2 * Zpar p β)) ^ 1020 / x ^ (2000 : ℝ)) ^ (1 / 4 : ℝ) ≤
        A1 * x ^ (-15 : ℝ) + K' ^ (1 / 4 : ℝ) * x ^ (-245 : ℝ) :=
    add_le_add (mul_le_mul_of_nonneg_left hYpow hA1) hE2
  have hEnn : 0 ≤ A1 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) + (16 * Clc ^ 2 * C₁ ^ 16 *
      (1 + Real.log (2 * Zpar p β)) ^ 1020 / x ^ (2000 : ℝ)) ^ (1 / 4 : ℝ) := by
    have : 0 < Ypar p β / 2 := by have := Ypar_pos p β; linarith
    positivity
  calc x ^ (4 : ℝ) * ((((Nat.log 2 ⌊Zpar p β⌋₊ + 1 : ℕ) : ℝ)) ^ 4 *
        (A1 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) + (16 * Clc ^ 2 * C₁ ^ 16 *
          (1 + Real.log (2 * Zpar p β)) ^ 1020 / x ^ (2000 : ℝ)) ^ (1 / 4 : ℝ)))
      ≤ x ^ (4 : ℝ) * ((81 * x ^ (4 : ℝ)) * (A1 * x ^ (-15 : ℝ) + K' ^ (1 / 4 : ℝ) * x ^ (-245 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hLz hE hEnn (by positivity)) (by positivity)
    _ = 81 * A1 * x ^ (-7 : ℝ) + 81 * K' ^ (1 / 4 : ℝ) * x ^ (-237 : ℝ) := by
        have e1 : x ^ (4 : ℝ) * x ^ (4 : ℝ) * x ^ (-15 : ℝ) = x ^ (-7 : ℝ) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
        have e2 : x ^ (4 : ℝ) * x ^ (4 : ℝ) * x ^ (-245 : ℝ) = x ^ (-237 : ℝ) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
        rw [← e1, ← e2]; ring
    _ ≤ 1 / 2 + 1 / 2 := by
        gcongr
        · have : x ^ (-7 : ℝ) = 1 / x ^ (7 : ℝ) := by rw [Real.rpow_neg hx0.le, one_div]
          rw [this, mul_one_div, div_le_iff₀ (by positivity)]; linarith
        · have : x ^ (-237 : ℝ) = 1 / x ^ (237 : ℝ) := by rw [Real.rpow_neg hx0.le, one_div]
          rw [this, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    _ = 1 := by norm_num


lemma cc_rpow_bound {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (hw : IsCutoff w)
    (p : ℕ) [Fact p.Prime] (β : ℝ) (C₁ Cd : ℝ) (hC₁ : 0 ≤ C₁)
    (hlam : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2)
    (hdiv : ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ^ 2 ≤ Cd * (n : ℝ) ^ (1 / 8 : ℝ))
    (n : ℕ) (hn : 1 ≤ n) : ‖cc F w p β n‖ ≤ C₁ * Cd * (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := norm_cc_le F w p β hw n
  have h2 := hlam n hn
  have h3 := hdiv n (by omega)
  have hsq : Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  calc ‖cc F w p β n‖ ≤ ‖lam F n‖ / Real.sqrt n := h1
    _ ≤ C₁ * (Cd * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [hsq]
        exact div_le_div_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 hC₁)) (by positivity)
    _ = C₁ * Cd * (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
        rw [mul_div_assoc, mul_div_assoc, ← Real.rpow_sub hn0]; norm_num; ring

end Up4D

/-! ## Lemma 3 (`span`): proof -/

namespace L3A
open Polynomial

/-- the column `ℓ¹` bound for integer determinants -/
lemma abs_det_le_prod_colsum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    |M.det| ≤ ∏ j, ∑ i, |M i j| := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, |M (σ i) i| := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ ≤ ∑ f : Fin n → Fin n, ∏ i, |M (f i) i| := by
        have hm : ∑ σ : Equiv.Perm (Fin n), ∏ i, |M (σ i) i| =
            ∑ f ∈ Finset.univ.map ⟨fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n),
              DFunLike.coe_injective⟩, ∏ i, |M (f i) i| := by
          rw [Finset.sum_map]; rfl
        rw [hm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = ∏ j, ∑ i, |M i j| := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- the resultant is at most the product of the column sums of the Sylvester matrix -/
lemma abs_resultant_le (f g : ℤ[X]) (m n : ℕ) (Hf Hg : ℤ) (hf : ∀ t, |f.coeff t| ≤ Hf)
    (hg : ∀ t, |g.coeff t| ≤ Hg) :
    |f.resultant g m n| ≤ ((n + 1) * Hg) ^ m * ((m + 1) * Hf) ^ n := by
  have hHf : 0 ≤ Hf := le_trans (abs_nonneg _) (hf 0)
  have hHg : 0 ≤ Hg := le_trans (abs_nonneg _) (hg 0)
  unfold resultant
  refine (abs_det_le_prod_colsum _).trans ?_
  -- the column sums
  have hcount : ∀ (a c : ℕ), ((Finset.univ : Finset (Fin (m + n))).filter
      (fun i : Fin (m + n) => (i : ℕ) ∈ Set.Icc a (a + c))).card ≤ c + 1 := by
    intro a c
    calc ((Finset.univ : Finset (Fin (m + n))).filter
          (fun i : Fin (m + n) => (i : ℕ) ∈ Set.Icc a (a + c))).card
        ≤ (Finset.Icc a (a + c)).card := by
          refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) ?_ ?_
          · intro i hi
            simpa using (Finset.mem_filter.mp hi).2
          · intro i _ i' _ h; exact Fin.ext h
      _ = c + 1 := by simp; omega
  have hcol : ∀ (a c : ℕ) (h : ℤ[X]) (H : ℤ), (∀ t, |h.coeff t| ≤ H) → 0 ≤ H →
      ∑ i : Fin (m + n), |(if (i : ℕ) ∈ Set.Icc a (a + c) then h.coeff (i - a) else 0)| ≤
        (c + 1) * H := by
    intro a c h H hH hH0
    calc ∑ i : Fin (m + n), |(if (i : ℕ) ∈ Set.Icc a (a + c) then h.coeff (i - a) else 0)|
        ≤ ∑ i : Fin (m + n), (if (i : ℕ) ∈ Set.Icc a (a + c) then H else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact hH _
          · simp
      _ = ((Finset.univ : Finset (Fin (m + n))).filter
            (fun i : Fin (m + n) => (i : ℕ) ∈ Set.Icc a (a + c))).card * H := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (c + 1) * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH0
          exact_mod_cast hcount a c
  rw [Fin.prod_univ_add]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (by positivity)
  · calc ∏ j : Fin m, ∑ i, |sylvester f g m n i (Fin.castAdd n j)|
        ≤ ∏ _j : Fin m, ((n + 1 : ℤ) * Hg) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
          intro j _
          simpa [sylvester] using hcol j n g Hg hg hHg
      _ = _ := by simp
  · calc ∏ j : Fin n, ∑ i, |sylvester f g m n i (Fin.natAdd m j)|
        ≤ ∏ _j : Fin n, ((m + 1 : ℤ) * Hf) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
          intro j _
          simpa [sylvester] using hcol j m f Hf hf hHf
      _ = _ := by simp

/-- the resultant step: an irreducible `F` not dividing `U` over `ℚ` cannot share a large common
divisor of values with `U` at an integer point. -/
lemma res_key (F U : ℤ[X]) (hF : Irreducible (F.map (Int.castRingHom ℚ)))
    (hU : ¬ F.map (Int.castRingHom ℚ) ∣ U.map (Int.castRingHom ℚ)) (x₀ M : ℤ)
    (hFx : M ∣ F.eval x₀) (hUx : M ∣ U.eval x₀) (HF HU : ℤ) (hcF : ∀ t, |F.coeff t| ≤ HF)
    (hcU : ∀ t, |U.coeff t| ≤ HU) :
    |M| ≤ ((U.natDegree + 1) * HU) ^ F.natDegree * ((F.natDegree + 1) * HF) ^ U.natDegree := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  have hdF : (F.map (Int.castRingHom ℚ)).natDegree = F.natDegree := natDegree_map_eq_of_injective hinj _
  have hdU : (U.map (Int.castRingHom ℚ)).natDegree = U.natDegree := natDegree_map_eq_of_injective hinj _
  have hcop : IsCoprime (F.map (Int.castRingHom ℚ)) (U.map (Int.castRingHom ℚ)) :=
    (hF.coprime_iff_not_dvd).mpr hU
  have hR : resultant F U ≠ 0 := by
    intro h0
    have := resultant_ne_zero _ _ hcop
    rw [resultant, hdF, hdU, ← resultant, resultant_map_map, h0, map_zero] at this
    exact this rfl
  have hFdeg : F.natDegree ≠ 0 := by
    intro h0
    have := hF.natDegree_pos
    omega
  obtain ⟨A, B', -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant F U (m := F.natDegree)
    (n := U.natDegree) le_rfl le_rfl (Or.inl hFdeg)
  have hdvd : M ∣ resultant F U := by
    have := congrArg (eval x₀) hAB
    rw [eval_C, eval_add, eval_mul, eval_mul] at this
    rw [← this]
    exact dvd_add (dvd_mul_of_dvd_left hFx _) (dvd_mul_of_dvd_left hUx _)
  calc |M| ≤ |resultant F U| := by
        have := Int.natAbs_le_of_dvd_ne_zero hdvd hR
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast this
    _ ≤ _ := abs_resultant_le F U _ _ HF HU hcF hcU

/-- the resultant bound with real coefficient bounds -/
lemma abs_resultant_le_real (f g : ℤ[X]) (m n : ℕ) (Hf Hg : ℝ)
    (hf : ∀ t, (|f.coeff t| : ℝ) ≤ Hf) (hg : ∀ t, (|g.coeff t| : ℝ) ≤ Hg) :
    (|f.resultant g m n| : ℝ) ≤ ((n + 1) * Hg) ^ m * ((m + 1) * Hf) ^ n := by
  have hf' : ∀ t, |f.coeff t| ≤ ⌊Hf⌋ := fun t => Int.le_floor.mpr (by exact_mod_cast hf t)
  have hg' : ∀ t, |g.coeff t| ≤ ⌊Hg⌋ := fun t => Int.le_floor.mpr (by exact_mod_cast hg t)
  have h := abs_resultant_le f g m n ⌊Hf⌋ ⌊Hg⌋ hf' hg'
  have h0f : (0 : ℝ) ≤ ⌊Hf⌋ := by exact_mod_cast le_trans (abs_nonneg _) (hf' 0)
  have h0g : (0 : ℝ) ≤ ⌊Hg⌋ := by exact_mod_cast le_trans (abs_nonneg _) (hg' 0)
  have h' : (|f.resultant g m n| : ℝ) ≤ ((n + 1) * (⌊Hg⌋ : ℝ)) ^ m * ((m + 1) * (⌊Hf⌋ : ℝ)) ^ n := by
    exact_mod_cast h
  refine h'.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _)
    (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by
      have : (0 : ℝ) ≤ Hg := h0g.trans (Int.floor_le _)
      positivity))
  · exact mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)

/-- the resultant step with real coefficient bounds -/
lemma res_key_real (F U : ℤ[X]) (hF : Irreducible (F.map (Int.castRingHom ℚ)))
    (hU : ¬ F.map (Int.castRingHom ℚ) ∣ U.map (Int.castRingHom ℚ)) (x₀ M : ℤ)
    (hFx : M ∣ F.eval x₀) (hUx : M ∣ U.eval x₀) (HF HU : ℝ)
    (hcF : ∀ t, (|F.coeff t| : ℝ) ≤ HF) (hcU : ∀ t, (|U.coeff t| : ℝ) ≤ HU) :
    (|M| : ℝ) ≤ ((U.natDegree + 1) * HU) ^ F.natDegree * ((F.natDegree + 1) * HF) ^ U.natDegree := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  have hdF : (F.map (Int.castRingHom ℚ)).natDegree = F.natDegree := natDegree_map_eq_of_injective hinj _
  have hdU : (U.map (Int.castRingHom ℚ)).natDegree = U.natDegree := natDegree_map_eq_of_injective hinj _
  have hcop : IsCoprime (F.map (Int.castRingHom ℚ)) (U.map (Int.castRingHom ℚ)) :=
    (hF.coprime_iff_not_dvd).mpr hU
  have hR : resultant F U ≠ 0 := by
    intro h0
    have := resultant_ne_zero _ _ hcop
    rw [resultant, hdF, hdU, ← resultant, resultant_map_map, h0, map_zero] at this
    exact this rfl
  have hFdeg : F.natDegree ≠ 0 := by
    intro h0
    have := hF.natDegree_pos
    omega
  obtain ⟨A, B', -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant F U (m := F.natDegree)
    (n := U.natDegree) le_rfl le_rfl (Or.inl hFdeg)
  have hdvd : M ∣ resultant F U := by
    have := congrArg (eval x₀) hAB
    rw [eval_C, eval_add, eval_mul, eval_mul] at this
    rw [← this]
    exact dvd_add (dvd_mul_of_dvd_left hFx _) (dvd_mul_of_dvd_left hUx _)
  have hle : |M| ≤ |resultant F U| := by
    have := Int.natAbs_le_of_dvd_ne_zero hdvd hR
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast this
  have hle' : (|M| : ℝ) ≤ ((|resultant F U| : ℤ) : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hle
  have h2 := abs_resultant_le_real F U F.natDegree U.natDegree HF HU hcF hcU
  rw [Int.cast_abs] at hle'
  exact hle'.trans h2

/-- the Mahler measure of an integer polynomial -/
noncomputable def Mz (f : ℤ[X]) : ℝ := (f.map (Int.castRingHom ℂ)).mahlerMeasure

lemma Mz_mul (f g : ℤ[X]) : Mz (f * g) = Mz f * Mz g := by
  simp only [Mz, Polynomial.map_mul, mahlerMeasure_mul]

lemma Mz_nonneg (f : ℤ[X]) : 0 ≤ Mz f := mahlerMeasure_nonneg _

lemma one_le_Mz {f : ℤ[X]} (hf : f ≠ 0) : 1 ≤ Mz f := one_le_mahlerMeasure_of_ne_zero hf

lemma Mz_le_of_dvd {f g : ℤ[X]} (h : f ∣ g) (hg : g ≠ 0) : Mz f ≤ Mz g := by
  obtain ⟨h', rfl⟩ := h
  rw [Mz_mul]
  have : h' ≠ 0 := right_ne_zero_of_mul hg
  exact le_mul_of_one_le_right (Mz_nonneg _) (one_le_Mz this)

lemma Mz_pow (f : ℤ[X]) (n : ℕ) : Mz (f ^ n) = Mz f ^ n := by
  induction n with
  | zero => simp [Mz]
  | succ n ih => rw [pow_succ, Mz_mul, ih, pow_succ]

lemma Mz_C (c : ℤ) : Mz (C c) = |c| := by
  rw [Mz, map_C, mahlerMeasure_const]
  simp [Int.cast_abs]

lemma abs_coeff_le_Mz (f : ℤ[X]) (t : ℕ) : (|f.coeff t| : ℝ) ≤ 2 ^ f.natDegree * Mz f := by
  have h := norm_coeff_le_choose_mul_mahlerMeasure t (f.map (Int.castRingHom ℂ))
  rw [coeff_map, natDegree_map_eq_of_injective (RingHom.injective_int _)] at h
  simp only [eq_intCast, Complex.norm_intCast] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Mz_nonneg f))
  exact_mod_cast Nat.choose_le_two_pow _ _

/-- the Mahler measure is at most the sum of the absolute values of the coefficients -/
lemma Mz_le_sum (f : ℤ[X]) :
    Mz f ≤ ∑ t ∈ Finset.range (f.natDegree + 1), (|f.coeff t| : ℝ) := by
  have h := mahlerMeasure_le_sum_norm_coeff (f.map (Int.castRingHom ℂ))
  refine h.trans (le_of_eq ?_)
  rw [Polynomial.sum_over_range' _ (fun _ => norm_zero) (f.natDegree + 1)
    (by rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]; omega)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Complex.norm_intCast]

lemma Mz_linear (a b : ℤ) : Mz (C a + C b * X) ≤ |a| + |b| := by
  refine (Mz_le_sum _).trans ?_
  by_cases hb : b = 0
  · subst hb; simp
  · have hd : (C a + C b * X).natDegree = 1 := by
      rw [add_comm]; exact natDegree_linear hb
    rw [hd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_C, coeff_C_mul,
      coeff_X]
    norm_num

lemma natDegree_ell_le (a b : ℤ) : (C a + C b * X).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans (by simp)

lemma natDegree_factor_le (a b d : ℤ) (e e' : ℕ) :
    ((C a + C b * X) ^ e * C d ^ e').natDegree ≤ e := by
  refine (natDegree_mul_le).trans ?_
  have h1 : ((C a + C b * X) ^ e).natDegree ≤ e :=
    (natDegree_pow_le).trans (by have := natDegree_ell_le a b; nlinarith)
  have h2 : (C d ^ e' : ℤ[X]).natDegree = 0 := by rw [← C_pow]; exact natDegree_C _
  omega

lemma Mz_factor_le (a b d : ℤ) (H : ℝ) (hH : 1 ≤ H) (ha : (|a| : ℝ) ≤ H) (hb : (|b| : ℝ) ≤ H)
    (hd : (|d| : ℝ) ≤ H) (e e' E : ℕ) (he : e ≤ E) (he' : e' ≤ E) :
    Mz ((C a + C b * X) ^ e * C d ^ e') ≤ (2 * H) ^ E * H ^ E := by
  rw [Mz_mul, Mz_pow, ← C_pow, Mz_C]
  have h1 : Mz (C a + C b * X) ≤ 2 * H := by
    have := Mz_linear a b
    push_cast at this
    linarith
  have h0 := Mz_nonneg (C a + C b * X)
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · calc Mz (C a + C b * X) ^ e ≤ (2 * H) ^ e := pow_le_pow_left₀ h0 h1 _
      _ ≤ (2 * H) ^ E := pow_le_pow_right₀ (by linarith) he
  · push_cast
    rw [abs_pow]
    calc (|(d : ℝ)|) ^ e' ≤ H ^ e' := pow_le_pow_left₀ (abs_nonneg _) hd _
      _ ≤ H ^ E := pow_le_pow_right₀ hH he'

/-- degree and coefficient bounds for the products used in the rank argument -/
lemma prod3_bound (a b d : Fin 3 → ℤ) (H : ℝ) (hH : 1 ≤ H)
    (hbd : ∀ i, (|a i| : ℝ) ≤ H ∧ (|b i| : ℝ) ≤ H ∧ (|d i| : ℝ) ≤ H) (e e' : Fin 3 → ℕ) (E : ℕ)
    (he : ∀ i, e i ≤ E) (he' : ∀ i, e' i ≤ E) :
    (∏ i, ((C (a i) + C (b i) * X) ^ (e i) * C (d i) ^ (e' i))).natDegree ≤ 3 * E ∧
      ∀ t, (|(∏ i, ((C (a i) + C (b i) * X) ^ (e i) * C (d i) ^ (e' i))).coeff t| : ℝ) ≤
        2 ^ (3 * E) * (2 * H) ^ (3 * E) * H ^ (3 * E) := by
  rw [Fin.prod_univ_three]
  have hdeg : ((C (a 0) + C (b 0) * X) ^ (e 0) * C (d 0) ^ (e' 0) *
      ((C (a 1) + C (b 1) * X) ^ (e 1) * C (d 1) ^ (e' 1)) *
      ((C (a 2) + C (b 2) * X) ^ (e 2) * C (d 2) ^ (e' 2))).natDegree ≤ 3 * E := by
    refine (natDegree_mul_le).trans ?_
    have := (natDegree_mul_le (p := (C (a 0) + C (b 0) * X) ^ (e 0) * C (d 0) ^ (e' 0))
      (q := (C (a 1) + C (b 1) * X) ^ (e 1) * C (d 1) ^ (e' 1)))
    have h0 := natDegree_factor_le (a 0) (b 0) (d 0) (e 0) (e' 0)
    have h1 := natDegree_factor_le (a 1) (b 1) (d 1) (e 1) (e' 1)
    have h2 := natDegree_factor_le (a 2) (b 2) (d 2) (e 2) (e' 2)
    have := he 0; have := he 1; have := he 2
    omega
  refine ⟨hdeg, fun t => ?_⟩
  refine (abs_coeff_le_Mz _ t).trans ?_
  have hM : Mz ((C (a 0) + C (b 0) * X) ^ (e 0) * C (d 0) ^ (e' 0) *
      ((C (a 1) + C (b 1) * X) ^ (e 1) * C (d 1) ^ (e' 1)) *
      ((C (a 2) + C (b 2) * X) ^ (e 2) * C (d 2) ^ (e' 2))) ≤
      ((2 * H) ^ E * H ^ E) * ((2 * H) ^ E * H ^ E) * ((2 * H) ^ E * H ^ E) := by
    rw [Mz_mul, Mz_mul]
    have g := fun i => Mz_factor_le (a i) (b i) (d i) H hH (hbd i).1 (hbd i).2.1 (hbd i).2.2
      (e i) (e' i) E (he i) (he' i)
    have n0 := Mz_nonneg ((C (a 0) + C (b 0) * X) ^ (e 0) * C (d 0) ^ (e' 0))
    have n1 := Mz_nonneg ((C (a 1) + C (b 1) * X) ^ (e 1) * C (d 1) ^ (e' 1))
    have n2 := Mz_nonneg ((C (a 2) + C (b 2) * X) ^ (e 2) * C (d 2) ^ (e' 2))
    have hp : (0 : ℝ) ≤ (2 * H) ^ E * H ^ E := by positivity
    exact mul_le_mul (mul_le_mul (g 0) (g 1) n1 hp) (g 2) n2 (by positivity)
  calc (2 : ℝ) ^ _ * Mz _ ≤ 2 ^ (3 * E) * (((2 * H) ^ E * H ^ E) * ((2 * H) ^ E * H ^ E) *
        ((2 * H) ^ E * H ^ E)) := by
        refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hdeg) hM (Mz_nonneg _) (by positivity)
    _ = 2 ^ (3 * E) * (2 * H) ^ (3 * E) * H ^ (3 * E) := by ring

/-- `p`-adic valuation of a product of nonzero integers -/
lemma padicValInt_multiset_prod (p : ℕ) [Fact p.Prime] (t : Multiset ℤ) (ht : ∀ y ∈ t, y ≠ 0) :
    padicValInt p t.prod = (t.map (padicValInt p)).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons y t ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      padicValInt.mul (ht y (Multiset.mem_cons_self _ _))
        (Multiset.prod_ne_zero fun h => ht 0 (Multiset.mem_cons_of_mem h) rfl),
      ih fun z hz => ht z (Multiset.mem_cons_of_mem hz)]

/-- factor selection: some nonconstant irreducible factor of `P` has a value at `x₀` divisible by
a large power of `p`. -/
lemma exists_factor (p : ℕ) [hp : Fact p.Prime] (P : ℤ[X]) (hP : P ≠ 0) (x₀ : ℤ) (j m : ℕ)
    (hm : 1 ≤ m) (hj : (p : ℤ) ^ j ∣ P.eval x₀)
    (hjm : |P.leadingCoeff| * (p : ℤ) ^ (P.natDegree * (m - 1)) < (p : ℤ) ^ j) :
    ∃ F : ℤ[X], Irreducible F ∧ F.natDegree ≠ 0 ∧ F ∣ P ∧ (p : ℤ) ^ m ∣ F.eval x₀ := by
  classical
  by_contra hcon
  push_neg at hcon
  set s := UniqueFactorizationMonoid.factors P with hs
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP
  have hmem : ∀ F ∈ s, Irreducible F ∧ F ∣ P := fun F hF =>
    ⟨UniqueFactorizationMonoid.irreducible_of_factor F hF,
      UniqueFactorizationMonoid.dvd_of_mem_factors hF⟩
  set c := (s.filter (fun F => F.natDegree = 0)).prod with hc
  set N := (s.filter (fun F => ¬ F.natDegree = 0)).prod with hN
  have hsprod : c * N = s.prod := Multiset.prod_filter_mul_prod_filter_not _
  have hcP : c ∣ P := by
    refine dvd_trans (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)) ?_
    rw [← hu]; exact dvd_mul_right _ _
  have hcdeg : c.natDegree = 0 := by
    rw [hc]
    have h0 : ∀ t : Multiset ℤ[X], (∀ F ∈ t, F.natDegree = 0) → t.prod.natDegree = 0 := by
      intro t ht
      induction t using Multiset.induction_on with
      | empty => simp
      | cons y t ih =>
        rw [Multiset.prod_cons]
        have := natDegree_mul_le (p := y) (q := t.prod)
        rw [ht y (Multiset.mem_cons_self _ _), ih fun z hz => ht z (Multiset.mem_cons_of_mem hz)]
          at this
        omega
    exact h0 _ fun F hF => (Multiset.mem_filter.mp hF).2
  have hc0 : c ≠ 0 := fun h => hP (by rw [h] at hcP; exact zero_dvd_iff.mp hcP)
  set c₀ := c.coeff 0
  have hcC : c = C c₀ := eq_C_of_natDegree_eq_zero hcdeg
  have hc₀ : c₀ ≠ 0 := fun h => hc0 (by rw [hcC, h, C_0])
  have hc₀lc : |c₀| ≤ |P.leadingCoeff| := by
    obtain ⟨Q, hQ⟩ := hcP
    have hlc : P.leadingCoeff = c₀ * Q.leadingCoeff := by
      rw [hQ, hcC, leadingCoeff_mul, leadingCoeff_C]
    have hQ0 : Q.leadingCoeff ≠ 0 := by
      intro h; rw [h, mul_zero, leadingCoeff_eq_zero] at hlc; exact hP hlc
    rw [hlc, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hQ0)
  -- valuations of the nonconstant factors
  have hval : ∀ F ∈ s.filter (fun F => ¬ F.natDegree = 0),
      F.eval x₀ ≠ 0 ∧ padicValInt p (F.eval x₀) ≤ F.natDegree * (m - 1) := by
    intro F hF
    obtain ⟨hFs, hFd⟩ := Multiset.mem_filter.mp hF
    have h1 := hcon F (hmem F hFs).1 hFd (hmem F hFs).2
    rw [padicValInt_dvd_iff] at h1
    push_neg at h1
    refine ⟨h1.1, ?_⟩
    have : padicValInt p (F.eval x₀) ≤ m - 1 := by omega
    exact this.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hFd))
  have hNdeg : N.natDegree ≤ P.natDegree := by
    have hNP : N ∣ P := by
      refine dvd_trans (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)) ?_
      rw [← hu]; exact dvd_mul_right _ _
    exact natDegree_le_of_dvd hNP hP
  have hN0 : (0 : ℤ[X]) ∉ s.filter (fun F => ¬ F.natDegree = 0) := fun h =>
    (UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_filter.mp h).1).ne_zero rfl
  have hNeval : N.eval x₀ ≠ 0 ∧ padicValInt p (N.eval x₀) ≤ N.natDegree * (m - 1) := by
    rw [hN, eval_multiset_prod, natDegree_multiset_prod _ hN0]
    have hne : ∀ y ∈ (s.filter (fun F => ¬ F.natDegree = 0)).map (eval x₀), y ≠ 0 := by
      intro y hy
      obtain ⟨F, hF, rfl⟩ := Multiset.mem_map.mp hy
      exact (hval F hF).1
    refine ⟨Multiset.prod_ne_zero fun h => hne 0 h rfl, ?_⟩
    rw [padicValInt_multiset_prod p _ hne, Multiset.map_map, ← Multiset.sum_map_mul_right]
    exact Multiset.sum_map_le_sum_map _ _ fun F hF => (hval F hF).2
  -- the unit
  have hu' : IsUnit ((u : ℤ[X]).eval x₀) := (u.isUnit.map (evalRingHom x₀))
  have hPeval : P.eval x₀ = c₀ * N.eval x₀ * (u : ℤ[X]).eval x₀ := by
    rw [← hu, ← hsprod, eval_mul, eval_mul, hcC, eval_C]
  have hPne : P.eval x₀ ≠ 0 := by
    rw [hPeval]
    exact mul_ne_zero (mul_ne_zero hc₀ hNeval.1) hu'.ne_zero
  have hvP : padicValInt p (P.eval x₀) ≤ padicValInt p c₀ + P.natDegree * (m - 1) := by
    rw [hPeval, padicValInt.mul (mul_ne_zero hc₀ hNeval.1) hu'.ne_zero,
      padicValInt.mul hc₀ hNeval.1]
    have : padicValInt p ((u : ℤ[X]).eval x₀) = 0 := by
      rcases Int.isUnit_iff.mp hu' with h | h <;> rw [h] <;> simp [padicValInt]
    rw [this]
    have := hNeval.2
    have := Nat.mul_le_mul_right (m - 1) hNdeg
    omega
  have hjv : j ≤ padicValInt p (P.eval x₀) :=
    ((padicValInt_dvd_iff j _).mp hj).resolve_left hPne
  have hc₀v : (p : ℤ) ^ padicValInt p c₀ ≤ |c₀| := by
    have := padicValInt_dvd (p := p) c₀
    have h2 := Int.le_of_dvd (abs_pos.mpr hc₀) ((dvd_abs _ _).mpr this)
    exact h2
  have : (p : ℤ) ^ j ≤ |P.leadingCoeff| * (p : ℤ) ^ (P.natDegree * (m - 1)) := by
    calc (p : ℤ) ^ j ≤ (p : ℤ) ^ (padicValInt p c₀ + P.natDegree * (m - 1)) :=
          pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) (hjv.trans hvP)
      _ = (p : ℤ) ^ padicValInt p c₀ * (p : ℤ) ^ (P.natDegree * (m - 1)) := pow_add _ _ _
      _ ≤ |P.leadingCoeff| * (p : ℤ) ^ (P.natDegree * (m - 1)) :=
          mul_le_mul_of_nonneg_right (hc₀v.trans hc₀lc) (by positivity)
  exact absurd hjm (not_lt.mpr this)

end L3A

namespace L3C
open L3A Polynomial


variable (F : ℤ[X]) [hF : Fact (Irreducible (F.map (Int.castRingHom ℚ)))]

local notation "Kf" => AdjoinRoot (F.map (Int.castRingHom ℚ))

instance : CharZero Kf :=
  charZero_of_injective_algebraMap (algebraMap ℚ Kf).injective

instance : FiniteDimensional ℚ Kf :=
  (AdjoinRoot.powerBasis hF.out.ne_zero).finite

instance : NumberField Kf := {}

lemma finrank_le : Module.finrank ℚ Kf = F.natDegree := by
  rw [(AdjoinRoot.powerBasis hF.out.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_map_eq_of_injective (RingHom.injective_int _)]

lemma aeval_root_eq_zero_iff (hprim : F.IsPrimitive) (V : ℤ[X]) :
    aeval (AdjoinRoot.root (F.map (Int.castRingHom ℚ))) V = 0 ↔ F ∣ V := by
  rw [← aeval_map_algebraMap ℚ]
  erw [AdjoinRoot.aeval_eq]
  rw [AdjoinRoot.mk_eq_zero, IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim]
  rfl

lemma height_root (hF0 : F ≠ 0) :
    NumberField.absLogHeight₁ (AdjoinRoot.root (F.map (Int.castRingHom ℚ))) ≤ Real.log (Mz F) := by
  set θ := AdjoinRoot.root (F.map (Int.castRingHom ℚ))
  have hx : IsAlgebraic ℚ θ := Algebra.IsAlgebraic.isAlgebraic θ
  have h0 : aeval θ F = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    erw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_self
  have hdvd : TauCeti.primitiveMinpoly θ ∣ F := (TauCeti.primitiveMinpoly_dvd_iff hx).mpr h0
  have hM : TauCeti.mahlerMeasure θ ≤ Mz F := by
    rw [TauCeti.mahlerMeasure_def]
    exact Mz_le_of_dvd hdvd hF0
  have hM1 : 1 ≤ TauCeti.mahlerMeasure θ := TauCeti.one_le_mahlerMeasure θ
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ θ
  have hdeg : 1 ≤ (minpoly ℚ θ).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral θ)
  have hh0 : 0 ≤ NumberField.absLogHeight₁ θ := NumberField.zero_le_absLogHeight₁ θ
  calc NumberField.absLogHeight₁ θ ≤ (minpoly ℚ θ).natDegree * NumberField.absLogHeight₁ θ := by
        have : (1 : ℝ) ≤ (minpoly ℚ θ).natDegree := by exact_mod_cast hdeg
        nlinarith
    _ = Real.log (TauCeti.mahlerMeasure θ) := hlog.symm
    _ ≤ Real.log (Mz F) := Real.log_le_log (by linarith) hM

lemma height_int {K : Type*} [Field K] [CharZero K] (a : ℤ) (H : ℝ) (hH : 1 ≤ H)
    (ha : (|a| : ℝ) ≤ H) : NumberField.absLogHeight₁ (a : K) ≤ Real.log H := by
  have e1 : ((a : ℤ) : K) = (((a : ℚ)) : K) := by push_cast; rfl
  rw [e1, NumberField.absLogHeight₁_ratCast]
  have e2 : Height.logHeight₁ (a : ℚ) = NumberField.absLogHeight₁ (a : ℚ) := by
    have := NumberField.absLogHeight₁_ratCast (F := ℚ) (a : ℚ)
    rw [Rat.cast_id] at this
    exact this.symm
  rw [e2, TailAux.absLogHeight_rat]
  have hr : ratHeight (a : ℚ) ≤ H := by
    unfold ratHeight
    rw [Rat.num_intCast, Rat.den_intCast]
    push_cast
    exact max_le ha hH
  exact Real.log_le_log (by unfold ratHeight; positivity) hr

variable {F} in
lemma height_beta (hF0 : F ≠ 0) (a b d : ℤ) (H : ℝ) (hH : 1 ≤ H) (ha : (|a| : ℝ) ≤ H)
    (hb : (|b| : ℝ) ≤ H) (hd : (|d| : ℝ) ≤ H) :
    NumberField.absLogHeight₁ (((a : Kf) + (b : Kf) * AdjoinRoot.root (F.map (Int.castRingHom ℚ)))
      / (d : Kf)) ≤ Real.log 2 + 3 * Real.log H + Real.log (Mz F) := by
  set θ := AdjoinRoot.root (F.map (Int.castRingHom ℚ))
  have alg : ∀ y : Kf, IsAlgebraic ℚ y := fun y => Algebra.IsAlgebraic.isAlgebraic y
  have h1 := NumberField.absLogHeight₁_mul_le (alg ((a : Kf) + (b : Kf) * θ)) (alg ((d : Kf)⁻¹))
  have h2 := NumberField.absLogHeight₁_add_le (alg (a : Kf)) (alg ((b : Kf) * θ))
  have h3 := NumberField.absLogHeight₁_mul_le (alg (b : Kf)) (alg θ)
  have h4 := NumberField.absLogHeight₁_inv (d : Kf)
  have ha' := height_int (K := Kf) a H hH ha
  have hb' := height_int (K := Kf) b H hH hb
  have hd' := height_int (K := Kf) d H hH hd
  have hθ := height_root F hF0
  rw [div_eq_mul_inv]
  linarith

end L3C

namespace L3L
open Polynomial

variable (p : ℕ) [hp : Fact p.Prime] (j : ℕ)

lemma eval_cast (V : ℤ[X]) (x₀ : ℤ) :
    ((V.eval x₀ : ℤ) : ZMod (p ^ j)) = aeval (x₀ : ZMod (p ^ j)) V := by
  rw [aeval_def, eval₂_at_intCast]; simp

lemma dvd_of_cast_eq_zero (y : ℤ) (h : (y : ZMod (p ^ j)) = 0) : (p : ℤ) ^ j ∣ y := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd y (p ^ j)).mp h
  exact_mod_cast this

lemma lift_eq (z : ZMod (p ^ j)) : ((((z.val : ℕ) : ℤ)) : ZMod (p ^ j)) = z := by
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma lift_unit (hj : 1 ≤ j) (z : (ZMod (p ^ j))ˣ) :
    ¬ (p : ℤ) ∣ (((z : ZMod (p ^ j)).val : ℕ) : ℤ) := by
  intro h
  have hc := ZMod.val_coe_unit_coprime z
  have h1 : p ∣ (z : ZMod (p ^ j)).val := by exact_mod_cast h
  have h2 : p ∣ p ^ j := dvd_pow_self p (by omega)
  have := Nat.dvd_gcd h1 h2
  rw [hc] at this
  exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)

lemma dvd_of_pow_dvd_mul (m : ℕ) (D w : ℤ) (hD : D ≠ 0) (hlt : |D| < (p : ℤ) ^ m)
    (h : (p : ℤ) ^ m ∣ D * w) : (p : ℤ) ∣ w := by
  by_contra hw
  have hirr : Irreducible (p : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).irreducible
  have hcop : IsCoprime ((p : ℤ) ^ m) w := ((hirr.coprime_iff_not_dvd).mpr hw).pow_left
  have hdD : (p : ℤ) ^ m ∣ D := hcop.dvd_of_dvd_mul_right h
  have := Int.le_of_dvd (abs_pos.mpr hD) ((dvd_abs _ _).mpr hdD)
  omega

lemma eq_of_dvd_sub (hj : 1 ≤ j) (z z' : (ZMod (p ^ j))ˣ) (hz : z ∈ Delta p j)
    (hz' : z' ∈ Delta p j)
    (h : (p : ℤ) ∣ (((z : ZMod (p ^ j)).val : ℕ) : ℤ) - (((z' : ZMod (p ^ j)).val : ℕ) : ℤ)) :
    z = z' := by
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  haveI : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  refine (delta_reduction_bijective p 1 j le_rfl hj).injOn hz hz' ?_
  ext
  simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, ZMod.castHom_apply,
    ZMod.cast_eq_val]
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (((z : ZMod (p ^ j)).val : ℕ) : ℤ)
    (((z' : ZMod (p ^ j)).val : ℕ) : ℤ) (p ^ 1)).mpr (by
      rw [dvd_sub_comm]; simpa using h)
  simpa using this

end L3L

namespace L3R
open Polynomial L3A L3C L3L

variable (F : ℤ[X]) [hF : Fact (Irreducible (F.map (Int.castRingHom ℚ)))]

local notation "Kf" => AdjoinRoot (F.map (Int.castRingHom ℚ))

/-- the algebraic number `(a + b θ)/d` attached to a triple -/
noncomputable def beta {ι : Type*} (a b d : ι → ℤ) (z : ι) : Kf :=
  ((a z : Kf) + (b z : Kf) * AdjoinRoot.root (F.map (Int.castRingHom ℚ))) / (d z : Kf)

lemma aeval_root_of_dvd (V : ℤ[X])
    (h : F.map (Int.castRingHom ℚ) ∣ V.map (Int.castRingHom ℚ)) :
    aeval (AdjoinRoot.root (F.map (Int.castRingHom ℚ))) V = 0 := by
  rw [← aeval_map_algebraMap ℚ]
  erw [AdjoinRoot.aeval_eq]
  exact AdjoinRoot.mk_eq_zero.mpr h

/-- **rank ≤ 2**: three multiplicatively independent `β` would give an exponent collision
modulo `q` whose resultant is too small to vanish modulo `p^m`. -/
lemma rank_le_two (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (hj : 1 ≤ j) (x : (ZMod (p ^ j))ˣ) (x₀ : ℤ)
    (hx₀ : (x₀ : ZMod (p ^ j)) = x) (m : ℕ) (hmj : m ≤ j) (hFx : (p : ℤ) ^ m ∣ F.eval x₀)
    (k : ℕ) (hk : F.natDegree ≤ k)
    (a b d : (ZMod (p ^ j))ˣ → ℤ) (S : Finset (ZMod (p ^ j))ˣ) (hSΔ : ∀ z ∈ S, z ∈ Delta p j)
    (hS : ∀ z ∈ S, (d z : ZMod (p ^ j)) * z = a z + b z * x) (hd0 : ∀ z ∈ S, d z ≠ 0)
    (H : ℝ) (hH : 1 ≤ H)
    (hbd : ∀ z ∈ S, (|a z| : ℝ) ≤ H ∧ (|b z| : ℝ) ≤ H ∧ (|d z| : ℝ) ≤ H)
    (E : ℕ) (hE : p - 1 < (E + 1) ^ 3)
    (hbig : ((3 * E + 1) * (2 * (2 ^ (3 * E) * (2 * H) ^ (3 * E) * H ^ (3 * E)))) ^ k *
      ((k + 1) * (2 ^ k * Mz F)) ^ (3 * E) < (p : ℝ) ^ m) :
    mulRank ((S.image (beta F a b d) : Finset Kf) : Set Kf) ≤ 2 := by
  classical
  by_contra hcon
  push_neg at hcon
  set θ := AdjoinRoot.root (F.map (Int.castRingHom ℚ))
  set S' := S.image (beta F a b d)
  set Uset : Set (Additive Kfˣ) :=
    (fun u : Kfˣ => Additive.ofMul u) '' {u : Kfˣ | (u : Kf) ∈ (S' : Set Kf)}
  have hUfin : Uset.Finite := (S'.finite_toSet.preimage Units.val_injective.injOn).image _
  obtain ⟨v, hvU, hind⟩ := RankAux.exists_indep Uset hUfin 3 (by
    have := hcon; unfold mulRank at this; exact this)
  choose u hu hvu using hvU
  have hind' : LinearIndependent ℤ (fun i => Additive.ofMul (u i)) := by
    have : (fun i => Additive.ofMul (u i)) = v := funext hvu
    rwa [this]
  have hu' : ∀ i, ∃ z ∈ S, beta F a b d z = (u i : Kf) := fun i => Finset.mem_image.mp (hu i)
  choose z hzS hzu using hu'
  -- the exponent collision
  let θe : (Fin 3 → Fin (E + 1)) → Delta p j := fun e =>
    ⟨z 0 ^ (e 0 : ℕ) * z 1 ^ (e 1 : ℕ) * z 2 ^ (e 2 : ℕ),
      mul_mem (mul_mem (pow_mem (hSΔ _ (hzS 0)) _) (pow_mem (hSΔ _ (hzS 1)) _))
        (pow_mem (hSΔ _ (hzS 2)) _)⟩
  have hcard : Fintype.card (Delta p j) < Fintype.card (Fin 3 → Fin (E + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      card_Delta p j hj (delta_reduction_bijective p 1 j le_rfl hj)]
    exact hE
  obtain ⟨e, e', hne, hee⟩ := Fintype.exists_ne_map_eq_of_card_lt θe hcard
  have hcoll : z 0 ^ (e 0 : ℕ) * z 1 ^ (e 1 : ℕ) * z 2 ^ (e 2 : ℕ) =
      z 0 ^ (e' 0 : ℕ) * z 1 ^ (e' 1 : ℕ) * z 2 ^ (e' 2 : ℕ) := congrArg Subtype.val hee
  set ai : Fin 3 → ℤ := fun i => a (z i)
  set bi : Fin 3 → ℤ := fun i => b (z i)
  set di : Fin 3 → ℤ := fun i => d (z i)
  set A := ∏ i, ((C (ai i) + C (bi i) * X) ^ (e i : ℕ) * C (di i) ^ (e' i : ℕ)) with hA
  set B := ∏ i, ((C (ai i) + C (bi i) * X) ^ (e' i : ℕ) * C (di i) ^ (e i : ℕ)) with hB
  set U := A - B with hU
  -- (1) `U(x₀) ≡ 0 (mod q)`
  have hUq : ((U.eval x₀ : ℤ) : ZMod (p ^ j)) = 0 := by
    rw [eval_cast, hx₀, hU, hA, hB]
    simp only [map_sub, map_prod, map_mul, map_pow, map_add, aeval_C, aeval_X,
      algebraMap_int_eq, eq_intCast, map_intCast]
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    have h0 := hS _ (hzS 0)
    have h1 := hS _ (hzS 1)
    have h2 := hS _ (hzS 2)
    simp only [ai, bi, di]
    rw [← h0, ← h1, ← h2]
    have hc : ((z 0 : ZMod (p ^ j)) ^ (e 0 : ℕ) * (z 1 : ZMod (p ^ j)) ^ (e 1 : ℕ) *
        (z 2 : ZMod (p ^ j)) ^ (e 2 : ℕ)) = (z 0 : ZMod (p ^ j)) ^ (e' 0 : ℕ) *
        (z 1 : ZMod (p ^ j)) ^ (e' 1 : ℕ) * (z 2 : ZMod (p ^ j)) ^ (e' 2 : ℕ) := by
      have := congrArg Units.val hcoll
      push_cast at this
      exact this
    linear_combination ((d (z 0) : ZMod (p ^ j)) ^ ((e 0 : ℕ) + (e' 0 : ℕ)) *
      (d (z 1) : ZMod (p ^ j)) ^ ((e 1 : ℕ) + (e' 1 : ℕ)) *
      (d (z 2) : ZMod (p ^ j)) ^ ((e 2 : ℕ) + (e' 2 : ℕ))) * hc
  have hUx : (p : ℤ) ^ m ∣ U.eval x₀ :=
    (pow_dvd_pow _ hmj).trans (dvd_of_cast_eq_zero p j _ hUq)
  -- (2) `U(θ) ≠ 0`
  have hdK : ∀ i, (di i : Kf) ≠ 0 := fun i => Int.cast_ne_zero.mpr (hd0 _ (hzS i))
  have hβ : ∀ i, (ai i : Kf) + (bi i : Kf) * θ = (di i : Kf) * (u i : Kf) := by
    intro i
    rw [← hzu i]
    unfold beta
    rw [eq_comm, mul_div_assoc', mul_div_cancel_left₀ _ (hdK i)]
  have hUθ : aeval θ U = ((di 0 : Kf) ^ ((e 0 : ℕ) + (e' 0 : ℕ)) *
      (di 1 : Kf) ^ ((e 1 : ℕ) + (e' 1 : ℕ)) * (di 2 : Kf) ^ ((e 2 : ℕ) + (e' 2 : ℕ))) *
      ((u 0 : Kf) ^ (e 0 : ℕ) * (u 1 : Kf) ^ (e 1 : ℕ) * (u 2 : Kf) ^ (e 2 : ℕ) -
        (u 0 : Kf) ^ (e' 0 : ℕ) * (u 1 : Kf) ^ (e' 1 : ℕ) * (u 2 : Kf) ^ (e' 2 : ℕ)) := by
    rw [hU, hA, hB]
    simp only [map_sub, map_prod, map_mul, map_pow, map_add, aeval_C, aeval_X,
      algebraMap_int_eq, eq_intCast, map_intCast]
    rw [Fin.prod_univ_three, Fin.prod_univ_three, hβ 0, hβ 1, hβ 2]
    ring
  have hne' : (u 0 : Kf) ^ (e 0 : ℕ) * (u 1 : Kf) ^ (e 1 : ℕ) * (u 2 : Kf) ^ (e 2 : ℕ) ≠
      (u 0 : Kf) ^ (e' 0 : ℕ) * (u 1 : Kf) ^ (e' 1 : ℕ) * (u 2 : Kf) ^ (e' 2 : ℕ) := by
    intro h
    have hU' : u 0 ^ (e 0 : ℕ) * u 1 ^ (e 1 : ℕ) * u 2 ^ (e 2 : ℕ) =
        u 0 ^ (e' 0 : ℕ) * u 1 ^ (e' 1 : ℕ) * u 2 ^ (e' 2 : ℕ) := by
      ext; push_cast; exact h
    have hA' := congrArg Additive.ofMul hU'
    simp only [ofMul_mul, ofMul_pow] at hA'
    have hz := Fintype.linearIndependent_iff.mp hind'
      (fun k => ((e k : ℕ) : ℤ) - ((e' k : ℕ) : ℤ)) (by
        simp only [Fin.sum_univ_three, sub_smul, natCast_zsmul]
        rw [show (0 : Additive Kfˣ) = _ - _ from (sub_eq_zero.mpr hA').symm]
        abel)
    apply hne
    funext k
    have := hz k
    exact Fin.ext (by omega)
  have hθU : aeval θ U ≠ 0 := by
    rw [hUθ]
    refine mul_ne_zero ?_ (sub_ne_zero.mpr hne')
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hdK 0)) (pow_ne_zero _ (hdK 1)))
      (pow_ne_zero _ (hdK 2))
  -- (3) `F ∤ U` over `ℚ`
  have hndvd : ¬ F.map (Int.castRingHom ℚ) ∣ U.map (Int.castRingHom ℚ) :=
    fun h => hθU (aeval_root_of_dvd F U h)
  -- (4) sizes
  have hb' : ∀ i, (|ai i| : ℝ) ≤ H ∧ (|bi i| : ℝ) ≤ H ∧ (|di i| : ℝ) ≤ H := fun i => hbd _ (hzS i)
  obtain ⟨hdA, hcA⟩ := prod3_bound ai bi di H hH hb' (fun i => (e i : ℕ)) (fun i => (e' i : ℕ)) E
    (fun i => Nat.lt_succ_iff.mp (e i).2) (fun i => Nat.lt_succ_iff.mp (e' i).2)
  obtain ⟨hdB, hcB⟩ := prod3_bound ai bi di H hH hb' (fun i => (e' i : ℕ)) (fun i => (e i : ℕ)) E
    (fun i => Nat.lt_succ_iff.mp (e' i).2) (fun i => Nat.lt_succ_iff.mp (e i).2)
  set HU : ℝ := 2 * (2 ^ (3 * E) * (2 * H) ^ (3 * E) * H ^ (3 * E)) with hHU
  set HF : ℝ := 2 ^ k * Mz F with hHF
  have hdU : U.natDegree ≤ 3 * E := (natDegree_sub_le _ _).trans (max_le hdA hdB)
  have hcU : ∀ t, (|U.coeff t| : ℝ) ≤ HU := by
    intro t
    rw [hU, coeff_sub]
    push_cast
    refine (abs_sub _ _).trans ?_
    have := hcA t
    have := hcB t
    rw [hHU]
    linarith
  have hF0 : F ≠ 0 := fun h => hF.out.ne_zero (by rw [h, Polynomial.map_zero])
  have hcF : ∀ t, (|F.coeff t| : ℝ) ≤ HF := by
    intro t
    refine (abs_coeff_le_Mz F t).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (Mz_nonneg F)
  have key := res_key_real F U hF.out hndvd x₀ ((p : ℤ) ^ m) hFx hUx HF HU hcF hcU
  have hHU1 : 1 ≤ HU := by
    rw [hHU]
    have : (1 : ℝ) ≤ 2 ^ (3 * E) * (2 * H) ^ (3 * E) * H ^ (3 * E) := by
      have h1 : (1 : ℝ) ≤ 2 ^ (3 * E) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (2 * H) ^ (3 * E) := one_le_pow₀ (by linarith)
      have h3 : (1 : ℝ) ≤ H ^ (3 * E) := one_le_pow₀ hH
      have := mul_le_mul h1 h2 zero_le_one (by positivity)
      nlinarith
    linarith
  have hHF1 : 1 ≤ HF := by
    rw [hHF]
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h2 := one_le_Mz hF0
    nlinarith
  have hpm : |(((p : ℤ) ^ m : ℤ) : ℝ)| = (p : ℝ) ^ m := by
    rw [abs_of_nonneg (by positivity)]; push_cast; ring
  rw [hpm] at key
  have hstep1 : ((U.natDegree + 1 : ℝ) * HU) ^ F.natDegree ≤ ((3 * E + 1 : ℝ) * HU) ^ k := by
    have hle : ((U.natDegree : ℝ) + 1) * HU ≤ (3 * E + 1) * HU := by
      have : (U.natDegree : ℝ) ≤ 3 * E := by exact_mod_cast hdU
      nlinarith
    calc ((U.natDegree + 1 : ℝ) * HU) ^ F.natDegree ≤ ((3 * E + 1 : ℝ) * HU) ^ F.natDegree :=
          pow_le_pow_left₀ (by positivity) hle _
      _ ≤ ((3 * E + 1 : ℝ) * HU) ^ k :=
          pow_le_pow_right₀ (by nlinarith) hk
  have hstep2 : ((F.natDegree + 1 : ℝ) * HF) ^ U.natDegree ≤ ((k + 1 : ℝ) * HF) ^ (3 * E) := by
    have hle : ((F.natDegree : ℝ) + 1) * HF ≤ (k + 1) * HF := by
      have : (F.natDegree : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    calc ((F.natDegree + 1 : ℝ) * HF) ^ U.natDegree ≤ ((k + 1 : ℝ) * HF) ^ U.natDegree :=
          pow_le_pow_left₀ (by positivity) hle _
      _ ≤ ((k + 1 : ℝ) * HF) ^ (3 * E) :=
          pow_le_pow_right₀ (by nlinarith) hdU
  have := key.trans (mul_le_mul hstep1 hstep2 (by positivity) (by positivity))
  rw [hHU, hHF] at this
  linarith

/-- the integer lift of a congruence `d z = a + b x` -/
lemma lift_cong (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (x : (ZMod (p ^ j))ˣ) (x₀ : ℤ)
    (hx₀ : (x₀ : ZMod (p ^ j)) = x) (z : (ZMod (p ^ j))ˣ) (a b d : ℤ)
    (h : (d : ZMod (p ^ j)) * z = a + b * x) :
    (p : ℤ) ^ j ∣ (a + b * x₀) - d * (((z : ZMod (p ^ j)).val : ℕ) : ℤ) := by
  apply dvd_of_cast_eq_zero p j
  have hz : ((((z : ZMod (p ^ j)).val : ℕ) : ℤ) : ZMod (p ^ j)) = z := L3L.lift_eq p j _
  rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_mul, hz, hx₀, ← h]
  ring

lemma beta_ne_zero (hprim : F.IsPrimitive) (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (hj : 1 ≤ j)
    (x : (ZMod (p ^ j))ˣ) (x₀ : ℤ) (hx₀ : (x₀ : ZMod (p ^ j)) = x) (m : ℕ) (hmj : m ≤ j)
    (hFx : (p : ℤ) ^ m ∣ F.eval x₀) {ι : Type*} (a b d : ι → ℤ) (zz : ι → (ZMod (p ^ j))ˣ)
    (i : ι) (hS : (d i : ZMod (p ^ j)) * zz i = a i + b i * x) (hd0 : d i ≠ 0)
    (hdm : |d i| < (p : ℤ) ^ m) : beta F a b d i ≠ 0 := by
  intro h0
  have hdK : (d i : Kf) ≠ 0 := Int.cast_ne_zero.mpr hd0
  have h1 : (a i : Kf) + (b i : Kf) * AdjoinRoot.root (F.map (Int.castRingHom ℚ)) = 0 := by
    unfold beta at h0
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h hdK
  have h2 : aeval (AdjoinRoot.root (F.map (Int.castRingHom ℚ))) (C (a i) + C (b i) * X) = 0 := by
    simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, map_intCast]
    exact h1
  have hdvd := (L3C.aeval_root_eq_zero_iff F hprim _).mp h2
  have hpm : (p : ℤ) ^ m ∣ a i + b i * x₀ := by
    have := (hFx.trans (eval_dvd hdvd (x := x₀)))
    simpa using this
  have hc := (pow_dvd_pow (p : ℤ) hmj).trans (lift_cong p j x x₀ hx₀ (zz i) (a i) (b i) (d i) hS)
  have hdz : (p : ℤ) ^ m ∣ d i * (((zz i : ZMod (p ^ j)).val : ℕ) : ℤ) := by
    have := dvd_sub hpm hc
    simpa using this
  exact L3L.lift_unit p j hj (zz i) (L3L.dvd_of_pow_dvd_mul p m _ _ hd0 hdm hdz)

lemma beta_inj (hprim : F.IsPrimitive) (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (hj : 1 ≤ j)
    (x : (ZMod (p ^ j))ˣ) (x₀ : ℤ) (hx₀ : (x₀ : ZMod (p ^ j)) = x) (m : ℕ) (hmj : m ≤ j)
    (hFx : (p : ℤ) ^ m ∣ F.eval x₀) (a b d : (ZMod (p ^ j))ˣ → ℤ) (z z' : (ZMod (p ^ j))ˣ)
    (hz : z ∈ Delta p j) (hz' : z' ∈ Delta p j)
    (hS : (d z : ZMod (p ^ j)) * z = a z + b z * x)
    (hS' : (d z' : ZMod (p ^ j)) * z' = a z' + b z' * x) (hd0 : d z ≠ 0) (hd0' : d z' ≠ 0)
    (hdm : |d z * d z'| < (p : ℤ) ^ m) (h : beta F a b d z = beta F a b d z') : z = z' := by
  set θ := AdjoinRoot.root (F.map (Int.castRingHom ℚ))
  have hdK : (d z : Kf) ≠ 0 := Int.cast_ne_zero.mpr hd0
  have hdK' : (d z' : Kf) ≠ 0 := Int.cast_ne_zero.mpr hd0'
  set V : ℤ[X] := C (d z') * (C (a z) + C (b z) * X) - C (d z) * (C (a z') + C (b z') * X)
  have h2 : aeval θ V = 0 := by
    simp only [V, map_sub, map_add, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast,
      map_intCast]
    unfold beta at h
    rw [div_eq_div_iff hdK hdK'] at h
    linear_combination h
  have hdvd := (L3C.aeval_root_eq_zero_iff F hprim _).mp h2
  have hpm : (p : ℤ) ^ m ∣ V.eval x₀ := hFx.trans (eval_dvd hdvd)
  have hc := (pow_dvd_pow (p : ℤ) hmj).trans (lift_cong p j x x₀ hx₀ z _ _ _ hS)
  have hc' := (pow_dvd_pow (p : ℤ) hmj).trans (lift_cong p j x x₀ hx₀ z' _ _ _ hS')
  set z₀ : ℤ := (((z : ZMod (p ^ j)).val : ℕ) : ℤ)
  set z₀' : ℤ := (((z' : ZMod (p ^ j)).val : ℕ) : ℤ)
  have hdz : (p : ℤ) ^ m ∣ (d z * d z') * (z₀ - z₀') := by
    have e : (d z * d z') * (z₀ - z₀') =
        V.eval x₀ - d z' * ((a z + b z * x₀) - d z * z₀) +
          d z * ((a z' + b z' * x₀) - d z' * z₀') := by
      simp only [V, eval_sub, eval_mul, eval_C, eval_add, eval_X]; ring
    rw [e]
    exact dvd_add (dvd_sub hpm (dvd_mul_of_dvd_right hc _)) (dvd_mul_of_dvd_right hc' _)
  exact L3L.eq_of_dvd_sub p j hj z z' hz hz'
    (L3L.dvd_of_pow_dvd_mul p m _ _ (mul_ne_zero hd0 hd0') hdm hdz)

end L3R

namespace L3R
open Polynomial L3A L3C L3L

/-- the classes counted by height packing -/
lemma card_le_packing (F : ℤ[X]) [hF : Fact (Irreducible (F.map (Int.castRingHom ℚ)))]
    (hprim : F.IsPrimitive) (k : ℕ) (CH : ℝ)
    (hpack : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ k →
      ∀ S : Finset K, (0 : K) ∉ S → mulRank (S : Set K) ≤ 2 → ∀ L : ℝ, 0 ≤ L →
        (∀ x ∈ S, NumberField.absLogHeight₁ x ≤ L) → (S.card : ℝ) ≤ CH * (1 + L) ^ 2)
    (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (hj : 1 ≤ j) (x : (ZMod (p ^ j))ˣ) (x₀ : ℤ)
    (hx₀ : (x₀ : ZMod (p ^ j)) = x) (m : ℕ) (hmj : m ≤ j) (hFx : (p : ℤ) ^ m ∣ F.eval x₀)
    (hk : F.natDegree ≤ k)
    (a b d : (ZMod (p ^ j))ˣ → ℤ) (S : Finset (ZMod (p ^ j))ˣ) (hSΔ : ∀ z ∈ S, z ∈ Delta p j)
    (hS : ∀ z ∈ S, (d z : ZMod (p ^ j)) * z = a z + b z * x) (hd0 : ∀ z ∈ S, d z ≠ 0)
    (H : ℝ) (hH : 1 ≤ H)
    (hbd : ∀ z ∈ S, (|a z| : ℝ) ≤ H ∧ (|b z| : ℝ) ≤ H ∧ (|d z| : ℝ) ≤ H)
    (hH2 : H ^ 2 < (p : ℝ) ^ m)
    (E : ℕ) (hE : p - 1 < (E + 1) ^ 3)
    (hbig : ((3 * E + 1) * (2 * (2 ^ (3 * E) * (2 * H) ^ (3 * E) * H ^ (3 * E)))) ^ k *
      ((k + 1) * (2 ^ k * Mz F)) ^ (3 * E) < (p : ℝ) ^ m) :
    (S.card : ℝ) ≤ CH * (1 + (Real.log 2 + 3 * Real.log H + Real.log (Mz F))) ^ 2 := by
  classical
  have hF0 : F ≠ 0 := fun h => hF.out.ne_zero (by rw [h, Polynomial.map_zero])
  have hrank := rank_le_two F p j hj x x₀ hx₀ m hmj hFx k hk a b d S hSΔ hS hd0 H hH hbd E hE hbig
  have hdm : ∀ z ∈ S, |d z| < (p : ℤ) ^ m := by
    intro z hz
    have h1 : (|d z| : ℝ) < (p : ℝ) ^ m := by
      have := (hbd z hz).2.2; nlinarith
    exact_mod_cast h1
  have hdm2 : ∀ z ∈ S, ∀ z' ∈ S, |d z * d z'| < (p : ℤ) ^ m := by
    intro z hz z' hz'
    have h1 : (|d z * d z'| : ℝ) < (p : ℝ) ^ m := by
      rw [abs_mul]
      have := (hbd z hz).2.2; have := (hbd z' hz').2.2
      calc (|(d z : ℝ)| * |(d z' : ℝ)|) ≤ H * H :=
            mul_le_mul (by assumption) (by assumption) (abs_nonneg _) (by linarith)
        _ = H ^ 2 := by ring
        _ < _ := hH2
    exact_mod_cast h1
  have hinj : Set.InjOn (beta F a b d) S := by
    intro z hz z' hz' h
    exact beta_inj F hprim p j hj x x₀ hx₀ m hmj hFx a b d z z' (hSΔ z hz) (hSΔ z' hz')
      (hS z hz) (hS z' hz') (hd0 z hz) (hd0 z' hz') (hdm2 z hz z' hz') h
  have hcard : (S.image (beta F a b d)).card = S.card := Finset.card_image_of_injOn hinj
  have h0 : (0 : AdjoinRoot (F.map (Int.castRingHom ℚ))) ∉ S.image (beta F a b d) := by
    intro h
    obtain ⟨z, hz, hz0⟩ := Finset.mem_image.mp h
    exact beta_ne_zero F hprim p j hj x x₀ hx₀ m hmj hFx a b d id z (hS z hz) (hd0 z hz)
      (hdm z hz) hz0
  have hMF := one_le_Mz hF0
  have hL0 : 0 ≤ Real.log 2 + 3 * Real.log H + Real.log (Mz F) := by
    have := Real.log_nonneg hH; have := Real.log_nonneg hMF
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
  rw [← hcard]
  refine hpack _ (by rw [finrank_le]; exact hk) _ h0 hrank _ hL0 ?_
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨ha, hb, hd⟩ := hbd z hz
  exact height_beta hF0 (a z) (b z) (d z) H hH ha hb hd

end L3R

namespace L3B
open Polynomial L3A

/-- the key of the direction class of `(a, b)` -/
def key (a b : ℤ) : Option ℚ := if b = 0 then none else some ((a : ℚ) / b)

lemma roots_ell (a b : ℤ) (hab : b = 0 → a ≠ 0) :
    (C (a : ℚ) + C (b : ℚ) * X).roots = if b = 0 then 0 else {((b : ℚ))⁻¹ * (-(a : ℚ))} := by
  split_ifs with hb
  · subst hb
    simp only [Int.cast_zero, C_0, zero_mul, add_zero]
    exact roots_C _
  · have : C (a : ℚ) + C (b : ℚ) * X = C (b : ℚ) * X - C (-(a : ℚ)) := by
      rw [C_neg]; ring
    rw [this, roots_C_mul_X_sub_C _ (by exact_mod_cast hb)]

lemma ell_ne_zero (a b : ℤ) (hab : b = 0 → a ≠ 0) : (C (a : ℚ) + C (b : ℚ) * X) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : ℚ[X] => f.coeff 0) h
  have h1 := congrArg (fun f : ℚ[X] => f.coeff 1) h
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_zero] at h0 h1
  norm_num at h0 h1
  exact hab (by exact_mod_cast h1) (by exact_mod_cast h0)

lemma bind_roots {ι : Type*} [DecidableEq ι] (a b : ι → ℤ) (I : Multiset ι) :
    (I.bind (fun z => if b z = 0 then (0 : Multiset ℚ) else {((b z : ℚ))⁻¹ * (-(a z : ℚ))})).map
      (fun t => some (-t)) = (I.filter (fun z => b z ≠ 0)).map (fun z => key (a z) (b z)) := by
  induction I using Multiset.induction_on with
  | empty => simp
  | cons z I ih =>
    rw [Multiset.cons_bind, Multiset.map_add, ih, Multiset.filter_cons]
    by_cases hb : b z = 0
    · simp [hb]
    · have : (b z : ℚ) ≠ 0 := by exact_mod_cast hb
      rw [if_neg hb, if_pos hb, Multiset.map_singleton, Multiset.singleton_add,
        Multiset.singleton_add, Multiset.map_cons]
      congr 1
      simp only [key, hb, if_false]
      congr 1
      field_simp

/-- **`P ≠ 0`**: equal products of pairwise non-proportional linear forms come from equal
multisets. -/
lemma eq_of_prod_eq {ι : Type*} [DecidableEq ι] (a b : ι → ℤ)
    (hn : Function.Injective (fun z => key (a z) (b z))) (hab : ∀ z, b z = 0 → a z ≠ 0)
    (cI cJ : ℤ) (hcI : cI ≠ 0) (hcJ : cJ ≠ 0) (I J : Multiset ι)
    (hcard : Multiset.card I = Multiset.card J)
    (h : C cJ * (I.map (fun z => C (a z) + C (b z) * X)).prod =
      C cI * (J.map (fun z => C (a z) + C (b z) * X)).prod) : I = J := by
  have hq := congrArg (Polynomial.map (Int.castRingHom ℚ)) h
  simp only [Polynomial.map_mul, Polynomial.map_multiset_prod, Multiset.map_map,
    Function.comp_def, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
    Int.coe_castRingHom] at hq
  have hr := congrArg Polynomial.roots hq
  have h0 : ∀ K : Multiset ι, (0 : ℚ[X]) ∉ K.map (fun z => C ((a z : ℤ) : ℚ) + C ((b z : ℤ) : ℚ) * X) := by
    intro K hK
    obtain ⟨z, -, hz⟩ := Multiset.mem_map.mp hK
    exact ell_ne_zero (a z) (b z) (hab z) hz
  rw [roots_C_mul _ (by exact_mod_cast hcJ), roots_C_mul _ (by exact_mod_cast hcI),
    roots_multiset_prod _ (h0 I), roots_multiset_prod _ (h0 J), Multiset.bind_map,
    Multiset.bind_map] at hr
  simp only [fun z => roots_ell (a z) (b z) (hab z)] at hr
  have hf := congrArg (Multiset.map (fun t : ℚ => some (-t))) hr
  rw [bind_roots, bind_roots] at hf
  have hfil : I.filter (fun z => b z ≠ 0) = J.filter (fun z => b z ≠ 0) := Multiset.map_injective hn hf
  have hfil0 : I.filter (fun z => ¬ b z ≠ 0) = J.filter (fun z => ¬ b z ≠ 0) := by
    have hc : Multiset.card (I.filter (fun z => ¬ b z ≠ 0)) =
        Multiset.card (J.filter (fun z => ¬ b z ≠ 0)) := by
      have e1 := congrArg Multiset.card (Multiset.filter_add_not (fun z => b z ≠ 0) I)
      have e2 := congrArg Multiset.card (Multiset.filter_add_not (fun z => b z ≠ 0) J)
      rw [Multiset.card_add] at e1 e2
      rw [hfil] at e1
      omega
    by_cases hw : ∃ w, b w = 0
    · obtain ⟨w, hw⟩ := hw
      have hall : ∀ K : Multiset ι, ∀ y ∈ K.filter (fun z => ¬ b z ≠ 0), y = w := by
        intro K y hy
        have hy0 : b y = 0 := by simpa using (Multiset.mem_filter.mp hy).2
        exact hn (by simp [key, hy0, hw])
      rw [Multiset.eq_replicate.mpr ⟨rfl, hall I⟩, Multiset.eq_replicate.mpr ⟨rfl, hall J⟩, hc]
    · push_neg at hw
      rw [Multiset.filter_eq_nil.mpr (fun z _ => by simpa using hw z),
        Multiset.filter_eq_nil.mpr (fun z _ => by simpa using hw z)]
  rw [← Multiset.filter_add_not (fun z => b z ≠ 0) I, ← Multiset.filter_add_not (fun z => b z ≠ 0) J,
    hfil, hfil0]

lemma Mz_multiset_prod (s : Multiset ℤ[X]) : Mz s.prod = (s.map Mz).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [Mz]
  | cons f s ih => rw [Multiset.prod_cons, Mz_mul, ih, Multiset.map_cons, Multiset.prod_cons]

lemma prod_le_pow {α : Type*} (s : Multiset α) (f : α → ℝ) (c : ℝ)
    (h : ∀ y ∈ s, 0 ≤ f y ∧ f y ≤ c) : (s.map f).prod ≤ c ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm (c ^ _)]
    have hy := h y (Multiset.mem_cons_self _ _)
    have ih' := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have h0 : 0 ≤ (s.map f).prod := Multiset.prod_nonneg fun t ht => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ht
      exact (h z (Multiset.mem_cons_of_mem hz)).1
    exact mul_le_mul hy.2 ih' h0 (hy.1.trans hy.2)

/-- the bound for one of the two products forming `P` -/
lemma half_bound {ι : Type*} (a b d : ι → ℤ) (H : ℝ) (hH : 1 ≤ H)
    (hbd : ∀ z, (|a z| : ℝ) ≤ H ∧ (|b z| : ℝ) ≤ H ∧ (|d z| : ℝ) ≤ H) (I J : Multiset ι) (k : ℕ)
    (hI : Multiset.card I = k) (hJ : Multiset.card J = k) :
    (C (J.map d).prod * (I.map (fun z => C (a z) + C (b z) * X)).prod).natDegree ≤ k ∧
      ∀ t, (|(C (J.map d).prod * (I.map (fun z => C (a z) + C (b z) * X)).prod).coeff t| : ℝ) ≤
        2 ^ k * ((2 * H) ^ k * H ^ k) := by
  have hdeg : (C (J.map d).prod * (I.map (fun z => C (a z) + C (b z) * X)).prod).natDegree ≤ k := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_multiset_prod_le _).trans ?_)
    rw [Multiset.map_map]
    have := Multiset.sum_le_card_nsmul (I.map ((fun f : ℤ[X] => f.natDegree) ∘
      (fun z => C (a z) + C (b z) * X))) 1 (by
        intro y hy
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
        exact natDegree_ell_le _ _)
    rw [Multiset.card_map, hI, smul_eq_mul, mul_one] at this
    exact this
  refine ⟨hdeg, fun t => (abs_coeff_le_Mz _ t).trans ?_⟩
  have hM : Mz (C (J.map d).prod * (I.map (fun z => C (a z) + C (b z) * X)).prod) ≤
      (2 * H) ^ k * H ^ k := by
    rw [Mz_mul, Mz_multiset_prod, Mz_C, Multiset.map_map]
    have h1 : (I.map (Mz ∘ fun z => C (a z) + C (b z) * X)).prod ≤ (2 * H) ^ k := by
      rw [← hI, ← Multiset.card_map (Mz ∘ fun z => C (a z) + C (b z) * X) I]
      have := prod_le_pow (I.map (Mz ∘ fun z => C (a z) + C (b z) * X)) id (2 * H) (by
        intro y hy
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
        refine ⟨Mz_nonneg _, ?_⟩
        have := Mz_linear (a z) (b z)
        push_cast at this
        simp only [Function.comp, id]
        linarith [(hbd z).1, (hbd z).2.1])
      simpa using this
    have h2 : (|((J.map d).prod : ℤ)| : ℝ) ≤ H ^ k := by
      rw [← hJ]
      have : (|((J.map d).prod : ℤ)| : ℝ) = (J.map (fun z => (|d z| : ℝ))).prod := by
        rw [Int.cast_multiset_prod, Multiset.map_map]
        clear h1 hdeg hbd hJ
        induction J using Multiset.induction_on with
        | empty => simp
        | cons y J ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, abs_mul]
          simp at ih ⊢
          exact Or.inl (by simpa [Function.comp_def] using ih)
      rw [this]
      exact prod_le_pow J _ H fun z _ => ⟨abs_nonneg _, (hbd z).2.2⟩
    rw [mul_comm]
    have h0 : 0 ≤ (I.map (Mz ∘ fun z => C (a z) + C (b z) * X)).prod :=
      Multiset.prod_nonneg fun t ht => by
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp ht
        exact Mz_nonneg _
    push_cast at h2 ⊢
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hdeg) hM (Mz_nonneg _) (by positivity)

/-- **dichotomy**: either the `k`-fold products of the selected residues are distinct, or a
nonzero integer polynomial of degree `≤ k` with small coefficients vanishes at `x` modulo `q`. -/
lemma dichotomy (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (hj : 1 ≤ j) (x : (ZMod (p ^ j))ˣ) (x₀ : ℤ)
    (hx₀ : (x₀ : ZMod (p ^ j)) = x) (a b d : (ZMod (p ^ j))ˣ → ℤ) (S : Finset (ZMod (p ^ j))ˣ)
    (hSΔ : ∀ z ∈ S, z ∈ Delta p j) (hS : ∀ z ∈ S, (d z : ZMod (p ^ j)) * z = a z + b z * x)
    (hd0 : ∀ z ∈ S, d z ≠ 0) (hab : ∀ z ∈ S, b z = 0 → a z ≠ 0)
    (hn : Set.InjOn (fun z => key (a z) (b z)) S) (H : ℝ) (hH : 1 ≤ H)
    (hbd : ∀ z ∈ S, (|a z| : ℝ) ≤ H ∧ (|b z| : ℝ) ≤ H ∧ (|d z| : ℝ) ≤ H) (k : ℕ) (hk : 1 ≤ k) :
    (S.card : ℝ) ^ k ≤ k.factorial * ((p - 1 : ℕ) : ℝ) ∨
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ k ∧
        (∀ t, (|P.coeff t| : ℝ) ≤ 2 * (2 ^ k * ((2 * H) ^ k * H ^ k))) ∧
        (p : ℤ) ^ j ∣ P.eval x₀ := by
  classical
  set ι := {z // z ∈ S}
  let a' : ι → ℤ := fun z => a z.1
  let b' : ι → ℤ := fun z => b z.1
  let d' : ι → ℤ := fun z => d z.1
  let π : Sym ι k → Delta p j := fun I =>
    ⟨((I : Multiset ι).map (fun z => z.1)).prod, Subgroup.multiset_prod_mem _ _ (by
      intro y hy
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
      exact hSΔ _ z.2)⟩
  by_cases hinj : Function.Injective π
  · left
    have hc := Fintype.card_le_of_injective π hinj
    rw [Sym.card_sym_eq_choose, ← Nat.card_eq_fintype_card (α := Delta p j),
      card_Delta p j hj (delta_reduction_bijective p 1 j le_rfl hj), Fintype.card_coe] at hc
    have h1 := Nat.pow_le_choose (α := ℝ) k (S.card + k - 1)
    rw [show S.card + k - 1 + 1 - k = S.card by omega] at h1
    have h2 : ((S.card + k - 1).choose k : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hc
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hf] at h1
    nlinarith
  · right
    obtain ⟨I, J, hIJ, hπ⟩ : ∃ I J, I ≠ J ∧ π I = π J := by
      by_contra h
      push_neg at h
      exact hinj fun I J e => by_contra fun hne => h I J hne e
    have hπ' : ((I : Multiset ι).map (fun z => ((z.1 : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)))).prod =
        ((J : Multiset ι).map (fun z => ((z.1 : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)))).prod := by
      have := congrArg (fun u : Delta p j => Units.coeHom (ZMod (p ^ j)) (u : (ZMod (p ^ j))ˣ)) hπ
      simp only [π] at this
      rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map] at this
      exact this
    set cI := ((I : Multiset ι).map d').prod
    set cJ := ((J : Multiset ι).map d').prod
    set AI := ((I : Multiset ι).map (fun z => C (a' z) + C (b' z) * X)).prod
    set AJ := ((J : Multiset ι).map (fun z => C (a' z) + C (b' z) * X)).prod
    refine ⟨C cJ * AI - C cI * AJ, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hcI : cI ≠ 0 := Multiset.prod_ne_zero fun h => by
        obtain ⟨z, -, hz⟩ := Multiset.mem_map.mp h
        exact hd0 _ z.2 hz
      have hcJ : cJ ≠ 0 := Multiset.prod_ne_zero fun h => by
        obtain ⟨z, -, hz⟩ := Multiset.mem_map.mp h
        exact hd0 _ z.2 hz
      have hinjι : Function.Injective (fun z : ι => key (a' z) (b' z)) :=
        fun z z' h => Subtype.ext (hn z.2 z'.2 h)
      have := eq_of_prod_eq a' b' hinjι (fun z => hab _ z.2) cI cJ hcI hcJ I J
        (by rw [Sym.card_coe, Sym.card_coe]) (sub_eq_zero.mp h0)
      exact hIJ (Sym.coe_injective this)
    · have h1 := (half_bound a' b' d' H hH (fun z => hbd _ z.2) I J k I.2
        J.2).1
      have h2 := (half_bound a' b' d' H hH (fun z => hbd _ z.2) J I k J.2
        I.2).1
      exact (natDegree_sub_le _ _).trans (max_le h1 h2)
    · intro t
      have h1 := (half_bound a' b' d' H hH (fun z => hbd _ z.2) I J k I.2
        J.2).2 t
      have h2 := (half_bound a' b' d' H hH (fun z => hbd _ z.2) J I k J.2
        I.2).2 t
      rw [coeff_sub]
      push_cast
      refine (abs_sub _ _).trans ?_
      linarith
    · apply L3L.dvd_of_cast_eq_zero p j
      rw [L3L.eval_cast, hx₀]
      have hl : ∀ K : Multiset ι, aeval (x : ZMod (p ^ j))
          (K.map (fun z => C (a' z) + C (b' z) * X)).prod =
          (K.map (fun z => (d' z : ZMod (p ^ j)))).prod *
            (K.map (fun z => ((z.1 : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)))).prod := by
        intro K
        rw [map_multiset_prod, Multiset.map_map, ← Multiset.prod_map_mul]
        congr 1
        refine Multiset.map_congr rfl fun z _ => ?_
        simp only [Function.comp, map_add, map_mul, aeval_C, aeval_X, algebraMap_int_eq,
          eq_intCast, map_intCast]
        exact (hS _ z.2).symm
      have hc : ∀ K : Multiset ι, ((K.map d').prod : ZMod (p ^ j)) =
          (K.map (fun z => (d' z : ZMod (p ^ j)))).prod := by
        intro K; rw [Int.cast_multiset_prod, Multiset.map_map]; rfl
      rw [map_sub, map_mul, map_mul, aeval_C, aeval_C, algebraMap_int_eq, eq_intCast,
        eq_intCast, hl, hl, hc, hc, hπ']
      ring

/-- **classes**: choose one triple per direction class; each class embeds into `R_{B₂}` via
`z ↦ z/s`. -/
lemma classes (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (hj : 2 ≤ j) (x : (ZMod (p ^ j))ˣ)
    (a b d : (ZMod (p ^ j))ˣ → ℤ) (T : Finset (ZMod (p ^ j))ˣ)
    (hTΔ : ∀ z ∈ T, z ∈ Delta p j) (hT : ∀ z ∈ T, (d z : ZMod (p ^ j)) * z = a z + b z * x)
    (hd0 : ∀ z ∈ T, d z ≠ 0) (hab : ∀ z ∈ T, b z = 0 → a z ≠ 0) (H B₂ : ℝ)
    (hbd : ∀ z ∈ T, (|a z| : ℝ) ≤ H ∧ (|b z| : ℝ) ≤ H ∧ (|d z| : ℝ) ≤ H)
    (hH2 : H ^ 2 ≤ (p : ℝ) ^ B₂) (hB₂ : (p : ℝ) ^ B₂ < (p : ℝ) ^ (j - j / 2)) :
    ∃ S ⊆ T, Set.InjOn (fun z => key (a z) (b z)) S ∧
      T.card ≤ S.card * (Up4B.RB p j B₂).card := by
  classical
  let κ := fun z => key (a z) (b z)
  let D := T.image κ
  have hσ : ∀ w, ∃ z, w ∈ D → z ∈ T ∧ κ z = w := by
    intro w
    by_cases hw : w ∈ D
    · obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp hw
      exact ⟨z, fun _ => ⟨hz, hzw⟩⟩
    · exact ⟨1, fun h => absurd h hw⟩
  choose σ hσ using hσ
  have hσinj : Set.InjOn σ D := by
    intro w hw w' hw' h
    rw [← (hσ w hw).2, ← (hσ w' hw').2, h]
  refine ⟨D.image σ, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact (hσ w hw).1
  · intro z hz z' hz' h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz')
    have h' : κ (σ w) = κ (σ w') := h
    rw [(hσ w hw).2, (hσ w' hw').2] at h'
    rw [h']
  rw [Finset.card_image_of_injOn hσinj]
  rw [Finset.card_eq_sum_card_fiberwise (f := κ) (t := D) (fun z hz => Finset.mem_image_of_mem κ hz)]
  calc ∑ w ∈ D, (T.filter (fun z => κ z = w)).card ≤ ∑ _w ∈ D, (Up4B.RB p j B₂).card := by
        refine Finset.sum_le_sum fun w hw => ?_
        obtain ⟨hvT, hvw⟩ := hσ w hw
        generalize σ w = v at hvT hvw
        refine Finset.card_le_card_of_injOn (fun z => Up4B.red p j (z * v⁻¹)) ?_ ?_
        · intro z hz
          obtain ⟨hzT, hzw⟩ := Finset.mem_filter.mp hz
          have hzv : κ z = κ v := hzw.trans hvw.symm
          have hmem : z * v⁻¹ ∈ Delta p j := mul_mem (hTΔ z hzT) (inv_mem (hTΔ v hvT))
          simp only [Finset.coe_filter, Up4B.RB, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and]
          refine ⟨Up4B.red_mem p j _ hmem, ?_⟩
          show HasRepOfHeight p (j / 2) (Up4B.red p j (z * v⁻¹)) ((p : ℝ) ^ B₂)
          have hz := hT z hzT
          have hv := hT v hvT
          obtain ⟨haz, hbz, hdz⟩ := hbd z hzT
          obtain ⟨hav, hbv, hdv⟩ := hbd v hvT
          have hHp : H < (p : ℝ) ^ (j - j / 2) := by
            have : H ≤ H ^ 2 ∨ H < 1 := by
              by_cases h1 : 1 ≤ H
              · left; nlinarith
              · right; linarith
            rcases this with h1 | h1
            · linarith
            · have : (1 : ℝ) ≤ (p : ℝ) ^ (j - j / 2) :=
                one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
              linarith
          have hH0 : 0 ≤ H := (abs_nonneg _).trans haz
          have hmul : ∀ s t : ℤ, (|s| : ℝ) ≤ H → (|t| : ℝ) ≤ H → |((s * t : ℤ) : ℝ)| ≤ (p : ℝ) ^ B₂ := by
            intro s t hs ht
            push_cast
            rw [abs_mul]
            calc |(s : ℝ)| * |(t : ℝ)| ≤ H * H := mul_le_mul hs ht (abs_nonneg _) hH0
              _ = H ^ 2 := by ring
              _ ≤ _ := hH2
          by_cases hb : b z = 0
          · have hbv0 : b v = 0 := by
              by_contra hbv0
              have h' : key (a z) (b z) = key (a v) (b v) := hzv
              unfold key at h'
              rw [if_pos hb, if_neg hbv0] at h'
              exact Option.some_ne_none _ h'.symm
            refine Up4C.ratio_rep p j z v (a v * d z) (a z * d v)
              (mul_ne_zero (hab v hvT hbv0) (hd0 z hzT)) (mul_ne_zero (hab z hzT hb) (hd0 v hvT))
              ((p : ℝ) ^ B₂)
              (hmul _ _ hav hdz) (hmul _ _ haz hdv) hB₂ ?_
            rw [hb] at hz; rw [hbv0] at hv
            push_cast
            rw [mul_assoc, hz, mul_assoc, hv]
            push_cast; ring
          · have hbv0 : b v ≠ 0 := by
              intro hbv0
              have h' : key (a z) (b z) = key (a v) (b v) := hzv
              unfold key at h'
              rw [if_neg hb, if_pos hbv0] at h'
              exact Option.some_ne_none _ h'
            have hrat : ((a z : ℚ) / b z) = (a v : ℚ) / b v := by
              have h' : key (a z) (b z) = key (a v) (b v) := hzv
              unfold key at h'
              rw [if_neg hb, if_neg hbv0] at h'
              exact Option.some_injective _ h'
            have hcross : a z * b v = a v * b z := by
              rw [div_eq_div_iff (by exact_mod_cast hb) (by exact_mod_cast hbv0)] at hrat
              exact_mod_cast hrat
            refine Up4C.ratio_rep p j z v (b v * d z) (b z * d v)
              (mul_ne_zero hbv0 (hd0 z hzT)) (mul_ne_zero hb (hd0 v hvT)) ((p : ℝ) ^ B₂)
              (hmul _ _ hbv hdz) (hmul _ _ hbz hdv) hB₂ ?_
            push_cast
            rw [mul_assoc, hz, mul_assoc, hv]
            have hc : ((a z : ℤ) : ZMod (p ^ j)) * (b v : ZMod (p ^ j)) =
                (a v : ZMod (p ^ j)) * (b z : ZMod (p ^ j)) := by
              have := congrArg (fun t : ℤ => (t : ZMod (p ^ j))) hcross
              push_cast at this
              exact this
            linear_combination hc
        · intro z hz z' hz' h
          have hzT := (Finset.mem_filter.mp hz).1
          have hz'T := (Finset.mem_filter.mp hz').1
          have hm := Up4B.red_injOn p j hj (mul_mem (hTΔ z hzT) (inv_mem (hTΔ v hvT)))
            (mul_mem (hTΔ z' hz'T) (inv_mem (hTΔ v hvT))) h
          simpa using hm
    _ = D.card * (Up4B.RB p j B₂).card := by rw [Finset.sum_const, smul_eq_mul]

end L3B

namespace L3D
open Polynomial

lemma two_le_pow (p : ℕ) (hp : 2 ≤ p) (n : ℕ) : (2 : ℝ) ^ n ≤ (p : ℝ) ^ n :=
  pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) n

lemma succ_le_pow (p : ℕ) (hp : 2 ≤ p) (n : ℕ) : ((n : ℝ) + 1) ≤ (p : ℝ) ^ n := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h' : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast h
  exact h'.trans (two_le_pow p hp n)

/-- the coefficient bound of `P` as a power of `p` -/
lemma HP_le (p : ℕ) (hp : 2 ≤ p) (k B' : ℕ) :
    2 * (2 ^ k * ((2 * (p : ℝ) ^ B') ^ k * ((p : ℝ) ^ B') ^ k)) ≤
      (p : ℝ) ^ (1 + 2 * k + 2 * k * B') := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := two_le_pow p hp k
  have h2 : (2 * (p : ℝ) ^ B') ^ k ≤ ((p : ℝ) ^ (B' + 1)) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (0 : ℝ) ≤ (p : ℝ) ^ B' := by positivity
    rw [pow_succ]; nlinarith
  calc 2 * (2 ^ k * ((2 * (p : ℝ) ^ B') ^ k * ((p : ℝ) ^ B') ^ k))
      ≤ (p : ℝ) * ((p : ℝ) ^ k * (((p : ℝ) ^ (B' + 1)) ^ k * ((p : ℝ) ^ B') ^ k)) := by
        gcongr
    _ = (p : ℝ) ^ (1 + 2 * k + 2 * k * B') := by ring

/-- the resultant bound as a power of `p` -/
lemma hbig_le (p : ℕ) (hp : 2 ≤ p) (k B' E : ℕ) (MF : ℝ) (hMF0 : 0 ≤ MF)
    (hMF : MF ≤ (p : ℝ) ^ (1 + 3 * k + 2 * k * B')) :
    ((3 * E + 1) * (2 * (2 ^ (3 * E) * (2 * (p : ℝ) ^ B') ^ (3 * E) * ((p : ℝ) ^ B') ^ (3 * E)))) ^ k *
      ((k + 1) * (2 ^ k * MF)) ^ (3 * E) ≤
      (p : ℝ) ^ (k + E * (k * (9 + 6 * B') + 6 * k + 3 * (1 + 3 * k + 2 * k * B'))) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have e1 : ((3 * E + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (3 * E) := by
    have := succ_le_pow p hp (3 * E); push_cast at this ⊢; linarith
  push_cast at e1
  have e2 : (2 : ℝ) ^ (3 * E) ≤ (p : ℝ) ^ (3 * E) := two_le_pow p hp _
  have e3 : (2 * (p : ℝ) ^ B') ^ (3 * E) ≤ ((p : ℝ) ^ (B' + 1)) ^ (3 * E) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (0 : ℝ) ≤ (p : ℝ) ^ B' := by positivity
    rw [pow_succ]; nlinarith
  have e4 : ((k : ℝ) + 1) ≤ (p : ℝ) ^ k := succ_le_pow p hp k
  have e5 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := two_le_pow p hp k
  calc ((3 * E + 1) * (2 * (2 ^ (3 * E) * (2 * (p : ℝ) ^ B') ^ (3 * E) *
        ((p : ℝ) ^ B') ^ (3 * E)))) ^ k * ((k + 1) * (2 ^ k * MF)) ^ (3 * E)
      ≤ ((p : ℝ) ^ (3 * E) * ((p : ℝ) * ((p : ℝ) ^ (3 * E) * ((p : ℝ) ^ (B' + 1)) ^ (3 * E) *
        ((p : ℝ) ^ B') ^ (3 * E)))) ^ k *
        ((p : ℝ) ^ k * ((p : ℝ) ^ k * (p : ℝ) ^ (1 + 3 * k + 2 * k * B'))) ^ (3 * E) := by
        gcongr
    _ = _ := by ring

end L3D

namespace L3D
open Polynomial L3A L3B L3C L3L L3R

/-- **Lemma 3, fixed `p` and `j`**: the set splits into classes, and the classes are few. -/
lemma core (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (x : (ZMod (p ^ j))ˣ) (B : ℝ) (B' k : ℕ)
    (hk : 1 ≤ k) (hBB' : B ≤ B') (CH : ℝ)
    (hpack : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ k →
      ∀ S : Finset K, (0 : K) ∉ S → mulRank (S : Set K) ≤ 2 → ∀ L : ℝ, 0 ≤ L →
        (∀ x ∈ S, NumberField.absLogHeight₁ x ≤ L) → (S.card : ℝ) ≤ CH * (1 + L) ^ 2)
    (hjJ : 4 * k * (k + 1) + 4 * k * (2 * B' + 1) + 2 * (1 + k + 2 * k * B') + 4 * B' + 2 < j)
    (hE : p - 1 < (j / (4 * k * (k * (9 + 6 * B') + 6 * k + 3 * (1 + 3 * k + 2 * k * B'))) + 1) ^ 3) :
    ∃ S : Finset (ZMod (p ^ j))ˣ,
      ((Finset.univ.filter (fun z : (ZMod (p ^ j))ˣ => z ∈ Delta p j ∧
        ∃ a b d : ℤ, (d : ZMod (p ^ j)) * (z : ZMod (p ^ j)) = a + b * (x : ZMod (p ^ j)) ∧
          0 < |d| ∧ (|d| : ℝ) ≤ (p : ℝ) ^ B ∧ (|a| : ℝ) ≤ (p : ℝ) ^ B ∧
          (|b| : ℝ) ≤ (p : ℝ) ^ B)).card ≤ S.card * (Up4B.RB p j ((2 * B' : ℕ) : ℝ)).card) ∧
      ((S.card : ℝ) ^ k ≤ k.factorial * ((p - 1 : ℕ) : ℝ) ∨
        (S.card : ℝ) ≤ CH * (1 + (Real.log 2 + 3 * Real.log ((p : ℝ) ^ B') +
          Real.log ((p : ℝ) ^ (1 + 3 * k + 2 * k * B')))) ^ 2) := by
  classical
  have hpp := hp.out
  have hp2 : 2 ≤ p := hpp.two_le
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
  have hj1 : 1 ≤ j := by omega
  have hj2 : 2 ≤ j := by omega
  set G := k * (9 + 6 * B') + 6 * k + 3 * (1 + 3 * k + 2 * k * B') with hG
  set H : ℝ := (p : ℝ) ^ B' with hH
  have hH1 : 1 ≤ H := one_le_pow₀ hp1
  have hpBH : (p : ℝ) ^ B ≤ H := by
    rw [hH, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hp1 hBB'
  set T := Finset.univ.filter (fun z : (ZMod (p ^ j))ˣ => z ∈ Delta p j ∧
        ∃ a b d : ℤ, (d : ZMod (p ^ j)) * (z : ZMod (p ^ j)) = a + b * (x : ZMod (p ^ j)) ∧
          0 < |d| ∧ (|d| : ℝ) ≤ (p : ℝ) ^ B ∧ (|a| : ℝ) ≤ (p : ℝ) ^ B ∧
          (|b| : ℝ) ≤ (p : ℝ) ^ B) with hT
  have hex : ∀ z, ∃ t : ℤ × ℤ × ℤ, z ∈ T → (z ∈ Delta p j ∧
      (t.2.2 : ZMod (p ^ j)) * (z : ZMod (p ^ j)) = t.1 + t.2.1 * (x : ZMod (p ^ j)) ∧
      0 < |t.2.2| ∧ (|t.2.2| : ℝ) ≤ (p : ℝ) ^ B ∧ (|t.1| : ℝ) ≤ (p : ℝ) ^ B ∧
      (|t.2.1| : ℝ) ≤ (p : ℝ) ^ B) := by
    intro z
    by_cases hz : z ∈ T
    · obtain ⟨hzΔ, a, b, d, h⟩ := (Finset.mem_filter.mp hz).2
      exact ⟨(a, b, d), fun _ => ⟨hzΔ, h⟩⟩
    · exact ⟨(0, 0, 0), fun h => absurd h hz⟩
  choose t ht using hex
  set a : (ZMod (p ^ j))ˣ → ℤ := fun z => (t z).1
  set b : (ZMod (p ^ j))ˣ → ℤ := fun z => (t z).2.1
  set d : (ZMod (p ^ j))ˣ → ℤ := fun z => (t z).2.2
  have hTΔ : ∀ z ∈ T, z ∈ Delta p j := fun z hz => (ht z hz).1
  have hTc : ∀ z ∈ T, (d z : ZMod (p ^ j)) * z = a z + b z * x := fun z hz => (ht z hz).2.1
  have hTd : ∀ z ∈ T, d z ≠ 0 := fun z hz => abs_pos.mp (ht z hz).2.2.1
  have hTb : ∀ z ∈ T, (|a z| : ℝ) ≤ H ∧ (|b z| : ℝ) ≤ H ∧ (|d z| : ℝ) ≤ H := fun z hz =>
    ⟨(ht z hz).2.2.2.2.1.trans hpBH, (ht z hz).2.2.2.2.2.trans hpBH,
      (ht z hz).2.2.2.1.trans hpBH⟩
  have hHj : ∀ n : ℕ, B' < n → H < (p : ℝ) ^ n := fun n hn =>
    pow_lt_pow_right₀ (by exact_mod_cast hpp.one_lt) hn
  have hTab : ∀ z ∈ T, b z = 0 → a z ≠ 0 := by
    intro z hz hb ha
    have h := hTc z hz
    rw [hb, ha] at h
    simp only [Int.cast_zero, zero_mul, add_zero] at h
    have h0 : ((d z : ℤ) : ZMod (p ^ j)) = 0 := (Units.mul_left_eq_zero z).mp h
    have hdv := dvd_of_cast_eq_zero p j _ h0
    have hle := Int.le_of_dvd (abs_pos.mpr (hTd z hz)) ((dvd_abs _ _).mpr hdv)
    have hle' : (p : ℝ) ^ j ≤ |(d z : ℝ)| := by exact_mod_cast hle
    have := hHj j (by omega)
    linarith [(hTb z hz).2.2]
  -- classes
  obtain ⟨S, hST, hSinj, hTS⟩ := classes p j hj2 x a b d T hTΔ hTc hTd hTab H ((2 * B' : ℕ) : ℝ)
    hTb (by rw [Real.rpow_natCast, hH, ← pow_mul, mul_comm]) (by
      rw [Real.rpow_natCast]
      exact pow_lt_pow_right₀ (by exact_mod_cast hpp.one_lt) (by omega))
  refine ⟨S, hTS, ?_⟩
  -- dichotomy
  set x₀ : ℤ := (((x : ZMod (p ^ j)).val : ℕ) : ℤ)
  have hx₀ : (x₀ : ZMod (p ^ j)) = x := lift_eq p j _
  rcases dichotomy p j hj1 x x₀ hx₀ a b d S (fun z hz => hTΔ z (hST hz))
    (fun z hz => hTc z (hST hz)) (fun z hz => hTd z (hST hz)) (fun z hz => hTab z (hST hz))
    hSinj H hH1 (fun z hz => hTb z (hST hz)) k hk with h | ⟨P, hP0, hPdeg, hPc, hPx⟩
  · exact Or.inl h
  right
  set m := j / (2 * k) with hm
  set E := j / (4 * k * G) with hEdef
  have hkpos : 0 < k := hk
  have h2km : 2 * k * m ≤ j := by
    have := Nat.div_mul_le_self j (2 * k); rw [← hm] at this; linarith
  have h2km' : j < 2 * k * m + 2 * k := by
    have := Nat.lt_div_mul_add (a := j) (b := 2 * k) (by positivity)
    rw [← hm] at this; linarith
  have hGE : 4 * k * G * E ≤ j := by
    have := Nat.div_mul_le_self j (4 * k * G); rw [← hEdef] at this; linarith
  have hm1 : 2 * B' + 1 ≤ m := by
    rw [hm, Nat.le_div_iff_mul_le (by positivity)]; nlinarith
  have hmj : m ≤ j := Nat.div_le_self _ _
  have hdm : k + E * G < m := by
    by_contra hcon
    push_neg at hcon
    have h1 : 4 * k * (k + E * G) ≥ 4 * k * m := Nat.mul_le_mul_left _ hcon
    nlinarith
  -- the factor
  have hHP := HP_le p hp2 k B'
  have hlc : |P.leadingCoeff| * (p : ℤ) ^ (P.natDegree * (m - 1)) < (p : ℤ) ^ j := by
    have hl : (|P.leadingCoeff| : ℝ) ≤ (p : ℝ) ^ (1 + 2 * k + 2 * k * B') := (hPc _).trans hHP
    have hexp : 1 + 2 * k + 2 * k * B' + P.natDegree * (m - 1) < j := by
      have : P.natDegree * (m - 1) ≤ k * (m - 1) := Nat.mul_le_mul_right _ hPdeg
      have : k * (m - 1) + k = k * m := by
        rw [← Nat.mul_succ]; congr 1; omega
      nlinarith
    have : (|P.leadingCoeff| : ℝ) * (p : ℝ) ^ (P.natDegree * (m - 1)) < (p : ℝ) ^ j := by
      calc (|P.leadingCoeff| : ℝ) * (p : ℝ) ^ (P.natDegree * (m - 1))
          ≤ (p : ℝ) ^ (1 + 2 * k + 2 * k * B') * (p : ℝ) ^ (P.natDegree * (m - 1)) :=
            mul_le_mul_of_nonneg_right hl (by positivity)
        _ = (p : ℝ) ^ (1 + 2 * k + 2 * k * B' + P.natDegree * (m - 1)) := (pow_add _ _ _).symm
        _ < (p : ℝ) ^ j := pow_lt_pow_right₀ (by exact_mod_cast hpp.one_lt) hexp
    exact_mod_cast this
  obtain ⟨F, hFirr, hFdeg, hFP, hFx⟩ := exists_factor p P hP0 x₀ j m (by omega) hPx hlc
  have hprim : F.IsPrimitive := hFirr.isPrimitive hFdeg
  have hFq : Irreducible (F.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hFirr
  haveI : Fact (Irreducible (F.map (Int.castRingHom ℚ))) := ⟨hFq⟩
  have hFk : F.natDegree ≤ k := (natDegree_le_of_dvd hFP hP0).trans hPdeg
  have hMF : Mz F ≤ (p : ℝ) ^ (1 + 3 * k + 2 * k * B') := by
    refine (Mz_le_of_dvd hFP hP0).trans ((Mz_le_sum P).trans ?_)
    calc ∑ t ∈ Finset.range (P.natDegree + 1), (|P.coeff t| : ℝ)
        ≤ ∑ _t ∈ Finset.range (P.natDegree + 1), (p : ℝ) ^ (1 + 2 * k + 2 * k * B') :=
          Finset.sum_le_sum fun t _ => (hPc t).trans hHP
      _ = (P.natDegree + 1) * (p : ℝ) ^ (1 + 2 * k + 2 * k * B') := by simp
      _ ≤ ((k : ℝ) + 1) * (p : ℝ) ^ (1 + 2 * k + 2 * k * B') := by
          gcongr
      _ ≤ (p : ℝ) ^ k * (p : ℝ) ^ (1 + 2 * k + 2 * k * B') := by
          gcongr; exact succ_le_pow p hp2 k
      _ = _ := by ring
  have hbig := hbig_le p hp2 k B' E (Mz F) (Mz_nonneg F) hMF
  have hbig' : ((3 * E + 1) * (2 * (2 ^ (3 * E) * (2 * H) ^ (3 * E) * H ^ (3 * E)))) ^ k *
      ((k + 1) * (2 ^ k * Mz F)) ^ (3 * E) < (p : ℝ) ^ m :=
    hbig.trans_lt (pow_lt_pow_right₀ (by exact_mod_cast hpp.one_lt) hdm)
  have hH2 : H ^ 2 < (p : ℝ) ^ m := by
    rw [hH, ← pow_mul]; exact pow_lt_pow_right₀ (by exact_mod_cast hpp.one_lt) (by omega)
  have hpk := card_le_packing F hprim k CH hpack p j hj1 x x₀ hx₀ m hmj hFx hFk a b d S
    (fun z hz => hTΔ z (hST hz)) (fun z hz => hTc z (hST hz)) (fun z hz => hTd z (hST hz)) H hH1
    (fun z hz => hTb z (hST hz)) hH2 E hE hbig'
  refine hpk.trans ?_
  have hMF1 := one_le_Mz (f := F) (fun h => hFq.ne_zero (by rw [h, Polynomial.map_zero]))
  have hL0 : 0 ≤ Real.log 2 + 3 * Real.log H + Real.log (Mz F) := by
    have := Real.log_nonneg hH1; have := Real.log_nonneg hMF1
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
  have hCH : 0 ≤ CH := by
    have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have h1 : 0 < (1 + (Real.log 2 + 3 * Real.log H + Real.log (Mz F))) ^ 2 := by positivity
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hlog : Real.log (Mz F) ≤ Real.log ((p : ℝ) ^ (1 + 3 * k + 2 * k * B')) :=
    Real.log_le_log (by linarith) hMF
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hCH

end L3D

namespace L3D

lemma card_le_of_pow (n k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 1 ≤ p)
    (h : (n : ℝ) ^ k ≤ k.factorial * (p - 1)) : (n : ℝ) ≤ k.factorial * p ^ (1 / (k : ℝ)) := by
  by_contra hcon
  push_neg at hcon
  have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hp0 : 0 < p := by linarith
  have h1 : ((k.factorial : ℝ) * p ^ (1 / (k : ℝ))) ^ k < (n : ℝ) ^ k :=
    pow_lt_pow_left₀ hcon (by positivity) (by omega)
  have h2 : ((k.factorial : ℝ) * p ^ (1 / (k : ℝ))) ^ k = (k.factorial : ℝ) ^ k * p := by
    rw [mul_pow, ← Real.rpow_natCast (p ^ (1 / (k : ℝ))), ← Real.rpow_mul hp0.le,
      one_div_mul_cancel (by exact_mod_cast (show k ≠ 0 by omega)), Real.rpow_one]
  have h3 : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ k := by
    calc (k.factorial : ℝ) = (k.factorial : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hf hk
  nlinarith

end L3D

open L3D in
/-- **Lemma 3** (`span`): for fixed `B, ε > 0` and `x ∈ Δ`, there are `O_{B,ε}(p^ε)` elements
`z ∈ Δ` with `dz ≡ a + bx (mod q)`, `0 < |d| ≤ p^B`, `|a|, |b| ≤ p^B` (under (scale)). -/
theorem lemma3_span (s c₁ c₂ B ε : ℝ) (hs : 1 / 3 < s ∧ s < 1) (hc : 0 < c₁ ∧ c₁ ≤ c₂)
    (hB : 0 < B) (hε : 0 < ε) :
    ∃ C : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      MuZero.InScale s c₁ c₂ p j → ∀ x ∈ MuZero.Delta p j,
        ((Finset.univ.filter (fun z : (ZMod (p ^ j))ˣ => z ∈ MuZero.Delta p j ∧
          ∃ a b d : ℤ, (d : ZMod (p ^ j)) * (z : ZMod (p ^ j)) = a + b * (x : ZMod (p ^ j)) ∧ 0 < |d| ∧
            (|d| : ℝ) ≤ (p : ℝ) ^ B ∧ (|a| : ℝ) ≤ (p : ℝ) ^ B ∧ (|b| : ℝ) ≤ (p : ℝ) ^ B)).card
          : ℝ) ≤ C * (p : ℝ) ^ ε := by
  open MuZero in
  set B' := ⌈B⌉₊ with hB'def
  have hBB' : B ≤ B' := Nat.le_ceil B
  have hB'1 : 1 ≤ B' := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set k := ⌈2 / ε⌉₊ + 1 with hkdef
  have hk1 : 1 ≤ k := by omega
  have hkε : 1 / (k : ℝ) ≤ ε / 2 := by
    have h1 : 2 / ε ≤ ⌈2 / ε⌉₊ := Nat.le_ceil _
    have h2 : (2 / ε : ℝ) < k := by rw [hkdef]; push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at h2
    nlinarith
  set K₁ := 1 + 3 * k + 2 * k * B'
  set G := k * (9 + 6 * B') + 6 * k + 3 * K₁ with hG
  set J₀ := 4 * k * (k + 1) + 4 * k * (2 * B' + 1) + 2 * (1 + k + 2 * k * B') + 4 * B' + 2
  obtain ⟨CH, hCH⟩ := MuZero.height_packing k 2
  obtain ⟨CR, PR, hCR⟩ := MuZero.Up4B.card_RB_le ((2 * B' : ℕ) : ℝ) s c₁ c₂ hs hc
    (by have : (1 : ℝ) ≤ B' := by exact_mod_cast hB'1
        push_cast; linarith)
  have hG0 : 0 < G := by positivity
  set a := c₁ / (4 * k * G)
  have ha : 0 < a := by have := hc.1; positivity
  obtain ⟨X, hX1, hX⟩ := MuZero.RankAux.eventually_cube a s ha hs.1
  set CR' := max CR 0 * (1 + 2 * (B' : ℝ)) ^ 2
  set CH' := max CH 0 * (2 + 3 * (B' : ℝ) + K₁) ^ 2
  obtain ⟨N₁, hN₁⟩ := MuZero.AsymAux.ev_nat (MuZero.AsymAux.ev_log_sq (ε / 4) CR' (by positivity))
  obtain ⟨N₂, hN₂⟩ := MuZero.AsymAux.ev_nat (MuZero.AsymAux.ev_log_sq (ε / 4) CH' (by positivity))
  refine ⟨k.factorial + 1, max (max (max PR N₁) (max N₂ ⌈X⌉₊)) (⌈((J₀ : ℝ)) ^ 3⌉₊ + 1),
    fun p hpf hP j hj hsc x hx => ?_⟩
  have hpp := hpf.out
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
  have hPR : PR ≤ p := by omega
  have hPN₁ : N₁ ≤ p := by omega
  have hPN₂ : N₂ ≤ p := by omega
  have hPX : X ≤ p := by
    have : ⌈X⌉₊ ≤ p := by omega
    exact (Nat.le_ceil X).trans (by exact_mod_cast this)
  have hPJ : (J₀ : ℝ) ^ 3 < p := by
    have : ⌈((J₀ : ℝ)) ^ 3⌉₊ + 1 ≤ p := by omega
    have h2 : ((J₀ : ℝ)) ^ 3 ≤ ⌈((J₀ : ℝ)) ^ 3⌉₊ := Nat.le_ceil _
    have h3 : ((⌈((J₀ : ℝ)) ^ 3⌉₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast this
    push_cast at h3; linarith
  -- the scale
  set y := a * (p : ℝ) ^ s / Real.log p with hy
  have hy0 : 0 ≤ y := by positivity
  have hcube : (p : ℝ) < y ^ 3 := hX p hPX
  have hyJ : (J₀ : ℝ) < y := by
    by_contra hcon; push_neg at hcon
    have : y ^ 3 ≤ (J₀ : ℝ) ^ 3 := pow_le_pow_left₀ hy0 hcon 3
    linarith
  have hjy : 4 * k * G * y ≤ j := by
    have h1 : c₁ * (p : ℝ) ^ s ≤ j * Real.log p := by
      have := hsc.1; rwa [Real.log_pow] at this
    have : 4 * k * G * y = c₁ * (p : ℝ) ^ s / Real.log p := by
      rw [hy]; simp only [a]; field_simp
    rw [this, div_le_iff₀ hlogp]; exact h1
  have hkG1 : (1 : ℝ) ≤ 4 * k * G := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have : (1 : ℝ) ≤ G := by exact_mod_cast hG0
    nlinarith
  have hjJ : J₀ < j := by
    have : (J₀ : ℝ) < j := by nlinarith
    exact_mod_cast this
  have hE : p - 1 < (j / (4 * k * G) + 1) ^ 3 := by
    have h1 : (j : ℝ) < (4 * k * G : ℕ) * ((j / (4 * k * G) : ℕ) + 1) := by
      have := Nat.lt_mul_div_succ j (show 0 < 4 * k * G by positivity)
      exact_mod_cast this
    have h2 : y < ((j / (4 * k * G) : ℕ) : ℝ) + 1 := by
      push_cast at h1
      by_contra hcon; push_neg at hcon
      nlinarith
    have h3 : (p : ℝ) < (((j / (4 * k * G) : ℕ) : ℝ) + 1) ^ 3 :=
      hcube.trans (pow_lt_pow_left₀ h2 hy0 (by norm_num))
    have h4 : p < (j / (4 * k * G) + 1) ^ 3 := by exact_mod_cast h3
    omega
  obtain ⟨S, hTS, hS⟩ := core p j x B B' k hk1 hBB' CH hCH hjJ hE
  have hlog0 : 0 ≤ Real.log p := hlogp.le
  have hpe : ∀ t : ℝ, 0 ≤ (p : ℝ) ^ t := fun t => by positivity
  -- the bound for `R_{2B'}`
  have hR : ((MuZero.Up4B.RB p j ((2 * B' : ℕ) : ℝ)).card : ℝ) ≤ (p : ℝ) ^ (ε / 4) := by
    have h1 := hCR p hPR j hj hsc
    have h2 : (1 + ((2 * B' : ℕ) : ℝ) * Real.log p) ≤ (1 + 2 * (B' : ℝ)) * (1 + Real.log p) := by
      push_cast; nlinarith
    have h3 : CR * (1 + ((2 * B' : ℕ) : ℝ) * Real.log p) ^ 2 ≤ CR' * (1 + Real.log p) ^ 2 := by
      calc CR * (1 + ((2 * B' : ℕ) : ℝ) * Real.log p) ^ 2
          ≤ max CR 0 * (1 + ((2 * B' : ℕ) : ℝ) * Real.log p) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max CR 0 * ((1 + 2 * (B' : ℝ)) * (1 + Real.log p)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) (le_max_right _ _)
        _ = CR' * (1 + Real.log p) ^ 2 := by simp only [CR']; ring
    exact h1.trans (h3.trans (hN₁ p hPN₁))
  -- the bound for the classes
  have hSb : (S.card : ℝ) ≤ k.factorial * (p : ℝ) ^ (1 / (k : ℝ)) + (p : ℝ) ^ (ε / 4) := by
    rcases hS with h | h
    · have h' : (S.card : ℝ) ^ k ≤ k.factorial * ((p : ℝ) - 1) := by
        rw [Nat.cast_sub hpp.one_le, Nat.cast_one] at h; exact h
      have := card_le_of_pow S.card k hk1 p hp1 h'
      linarith [hpe (ε / 4)]
    · refine h.trans ?_
      have hL : Real.log 2 + 3 * Real.log ((p : ℝ) ^ B') + Real.log ((p : ℝ) ^ K₁) ≤
          1 + (3 * B' + K₁) * Real.log p := by
        rw [Real.log_pow, Real.log_pow]
        have : Real.log 2 < 1 := by
          have := Real.log_two_lt_d9; linarith
        push_cast; nlinarith
      have h2 : 1 + (Real.log 2 + 3 * Real.log ((p : ℝ) ^ B') + Real.log ((p : ℝ) ^ K₁)) ≤
          (2 + 3 * (B' : ℝ) + K₁) * (1 + Real.log p) := by
        have : (0 : ℝ) ≤ (3 * B' + K₁) := by positivity
        nlinarith
      have h0 : 0 ≤ 1 + (Real.log 2 + 3 * Real.log ((p : ℝ) ^ B') + Real.log ((p : ℝ) ^ K₁)) := by
        rw [Real.log_pow, Real.log_pow]
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
        positivity
      calc CH * (1 + (Real.log 2 + 3 * Real.log ((p : ℝ) ^ B') + Real.log ((p : ℝ) ^ K₁))) ^ 2
          ≤ max CH 0 * (1 + (Real.log 2 + 3 * Real.log ((p : ℝ) ^ B') +
              Real.log ((p : ℝ) ^ K₁))) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max CH 0 * ((2 + 3 * (B' : ℝ) + K₁) * (1 + Real.log p)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h2 2) (le_max_right _ _)
        _ = CH' * (1 + Real.log p) ^ 2 := by simp only [CH']; ring
        _ ≤ (p : ℝ) ^ (ε / 4) := hN₂ p hPN₂
        _ ≤ _ := by
            have : (0 : ℝ) ≤ k.factorial * (p : ℝ) ^ (1 / (k : ℝ)) := by positivity
            linarith
  -- assembly
  have hT := (Nat.cast_le (α := ℝ)).mpr hTS
  rw [Nat.cast_mul] at hT
  refine hT.trans ?_
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  calc (S.card : ℝ) * (MuZero.Up4B.RB p j ((2 * B' : ℕ) : ℝ)).card
      ≤ (k.factorial * (p : ℝ) ^ (1 / (k : ℝ)) + (p : ℝ) ^ (ε / 4)) * (p : ℝ) ^ (ε / 4) :=
        mul_le_mul hSb hR (Nat.cast_nonneg _) (by positivity)
    _ = k.factorial * (p : ℝ) ^ (1 / (k : ℝ) + ε / 4) + (p : ℝ) ^ (ε / 4 + ε / 4) := by
        rw [Real.rpow_add hp0, Real.rpow_add hp0]; ring
    _ ≤ k.factorial * (p : ℝ) ^ ε + (p : ℝ) ^ ε := by
        gcongr <;> first | exact hp1 | linarith
    _ = _ := by push_cast; ring


/-! ## (individual): proof -/

section IndSec
open scoped Real


namespace IndA

variable {M : ℕ} [NeZero M] (F : Newform M 2)

/-- the point `u + i y` of `ℍ` -/
def pt (u y : ℝ) (hy : 0 < y) : ℍ := ⟨(u : ℂ) + y * I, by simpa using hy⟩

lemma coeff_integral (y : ℝ) (hy : 0 < y) (n : ℕ) :
    ∫ u in (0 : ℝ)..1, (F.toCuspForm : ℍ → ℂ) (pt u y hy) * exp (-(2 * π * I * n * u)) =
      coeffF F n * Real.exp (-(2 * π * n * y)) := by
  have h := ModularFormClass.qExpansion_coeff_eq_intervalIntegral (F := CuspForm _ 2) (k := 2)
    (f := F.toCuspForm) (h := 1) one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map M) n hy
  unfold coeffF
  rw [h]
  simp only [one_div, Complex.ofReal_one, inv_one, one_mul]
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [Function.Periodic.qParam, pt]
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_exp]
  rw [mul_comm (cexp _) (F.toCuspForm _), mul_assoc (F.toCuspForm _)]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma cusp_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u y : ℝ) (hy : 0 < y),
    ‖(F.toCuspForm : ℍ → ℂ) (pt u y hy)‖ ≤ C / y := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound (k := 2) F.toCuspForm
  refine ⟨max C 0, le_max_right _ _, fun u y hy => ?_⟩
  have := hC (pt u y hy)
  have him : (pt u y hy).im = y := by simp [pt]
  rw [him] at this
  norm_num at this
  exact this.trans (div_le_div_of_nonneg_right (le_max_left _ _) hy.le)

lemma continuous_line (y : ℝ) (hy : 0 < y) :
    Continuous fun u : ℝ => (F.toCuspForm : ℍ → ℂ) (pt u y hy) := by
  have hc : Continuous (F.toCuspForm : ℍ → ℂ) :=
    (ModularFormClass.holo F.toCuspForm).continuous
  refine hc.comp ?_
  unfold pt
  exact UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (Complex.continuous_ofReal.add continuous_const)

/-- the trigonometric polynomial with coefficients `c` on `s` -/
noncomputable def trig (s : Finset ℕ) (c : ℕ → ℂ) (v : ℝ) : ℂ :=
  ∑ n ∈ s, c n * exp (2 * π * I * n * v)

lemma trig_periodic (s : Finset ℕ) (c : ℕ → ℂ) : Function.Periodic (trig s c) 1 := by
  intro v
  unfold trig
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  rw [show 2 * π * I * n * ((v + 1 : ℝ) : ℂ) = 2 * π * I * n * v + n * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma continuous_trig (s : Finset ℕ) (c : ℕ → ℂ) : Continuous (trig s c) := by
  unfold trig; fun_prop

lemma block_eq (s : Finset ℕ) (c : ℕ → ℂ) (y : ℝ) (hy : 0 < y) (t : ℝ) :
    ∑ n ∈ s, c n * coeffF F n * Real.exp (-(2 * π * n * y)) * exp (2 * π * I * n * t) =
      ∫ u in (0 : ℝ)..1, (F.toCuspForm : ℍ → ℂ) (pt u y hy) * trig s c (t - u) := by
  unfold trig
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun n _ => by
    apply Continuous.intervalIntegrable
    exact (continuous_line F y hy).mul (by fun_prop))]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : ∀ u : ℝ, (F.toCuspForm : ℍ → ℂ) (pt u y hy) * (c n * exp (2 * π * I * n * ((t - u : ℝ) : ℂ))) =
      (c n * exp (2 * π * I * n * t)) *
        ((F.toCuspForm : ℍ → ℂ) (pt u y hy) * exp (-(2 * π * I * n * u))) := by
    intro u
    rw [show 2 * π * I * n * ((t - u : ℝ) : ℂ) = 2 * π * I * n * t + -(2 * π * I * n * u) by
      push_cast; ring, Complex.exp_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, coeff_integral]
  push_cast
  ring

lemma block_le (C : ℝ) (hC : 0 ≤ C) (hb : ∀ (u y : ℝ) (hy : 0 < y),
    ‖(F.toCuspForm : ℍ → ℂ) (pt u y hy)‖ ≤ C / y)
    (s : Finset ℕ) (c : ℕ → ℂ) (y : ℝ) (hy : 0 < y) (t : ℝ) :
    ‖∑ n ∈ s, c n * coeffF F n * Real.exp (-(2 * π * n * y)) * exp (2 * π * I * n * t)‖ ≤
      C / y * ∫ v in (0 : ℝ)..1, ‖trig s c v‖ := by
  rw [block_eq F s c y hy t]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have h1 : ∫ u in (0 : ℝ)..1, ‖(F.toCuspForm : ℍ → ℂ) (pt u y hy) * trig s c (t - u)‖ ≤
      ∫ u in (0 : ℝ)..1, C / y * ‖trig s c (t - u)‖ := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun u _ => ?_
    · apply Continuous.intervalIntegrable
      exact ((continuous_line F y hy).mul ((continuous_trig s c).comp
        (continuous_const.sub continuous_id))).norm
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul ((continuous_trig s c).comp
        (continuous_const.sub continuous_id)).norm
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb u y hy) (norm_nonneg _)
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul]
  have hsub : ∫ u in (0 : ℝ)..1, ‖trig s c (t - u)‖ = ∫ v in (t - 1)..(t - 0), ‖trig s c v‖ :=
    intervalIntegral.integral_comp_sub_left (fun v => ‖trig s c v‖) t
  have hper : Function.Periodic (fun v => ‖trig s c v‖) 1 := fun v => by
    show ‖trig s c (v + 1)‖ = ‖trig s c v‖
    rw [trig_periodic s c v]
  have h2 := hper.intervalIntegral_add_eq (t - 1) 0
  have e1 : t - 1 + 1 = t - 0 := by ring
  have e2 : (0 : ℝ) + 1 = 1 := by ring
  rw [e1, e2] at h2
  rw [hsub, h2]

/-- forward second difference -/
def D2 (c : ℕ → ℂ) (n : ℕ) : ℂ := c (n + 2) - 2 * c (n + 1) + c n

lemma sum_shift (c : ℕ → ℂ) (z : ℂ) (N : ℕ) (hcN : ∀ n, N ≤ n → c n = 0) (k : ℕ) :
    ∑ n ∈ Finset.range (N + k), c n * z ^ n = ∑ n ∈ Finset.range N, c n * z ^ n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← add_assoc, Finset.sum_range_succ, ih, hcN _ (by omega), zero_mul, add_zero]

lemma second_diff_identity (c : ℕ → ℂ) (z : ℂ) (N : ℕ) (hc0 : c 0 = 0) (hc1 : c 1 = 0)
    (hcN : ∀ n, N ≤ n → c n = 0) :
    (1 - z) ^ 2 * ∑ n ∈ Finset.range N, c n * z ^ n =
      ∑ n ∈ Finset.range N, D2 c n * z ^ (n + 2) := by
  set S := ∑ n ∈ Finset.range N, c n * z ^ n
  have h2 : ∑ n ∈ Finset.range N, c (n + 2) * z ^ (n + 2) = S := by
    have := sum_shift c z N hcN 2
    rw [show N + 2 = (N + 1) + 1 by ring, Finset.sum_range_succ', Finset.sum_range_succ'] at this
    simp only [hc0, hc1, zero_mul, add_zero] at this
    exact this
  have h1 : ∑ n ∈ Finset.range N, c (n + 1) * z ^ (n + 2) = z * S := by
    have := sum_shift c z N hcN 1
    rw [Finset.sum_range_succ'] at this
    simp only [hc0, zero_mul, add_zero] at this
    calc ∑ n ∈ Finset.range N, c (n + 1) * z ^ (n + 2)
        = z * ∑ k ∈ Finset.range N, c (k + 1) * z ^ (k + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
      _ = z * S := by rw [this]
  have h0 : ∑ n ∈ Finset.range N, c n * z ^ (n + 2) = z ^ 2 * S := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  have e : ∀ n, D2 c n * z ^ (n + 2) =
      (c (n + 2) * z ^ (n + 2) - 2 * (c (n + 1) * z ^ (n + 2))) + c n * z ^ (n + 2) := by
    intro n; unfold D2; ring
  rw [Finset.sum_congr rfl fun n _ => e n, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h2, h1, h0]
  ring

lemma norm_one_sub_exp (v : ℝ) :
    ‖1 - exp (2 * π * I * v)‖ = 2 * |Real.sin (π * v)| := by
  rw [norm_sub_rev, show 2 * π * I * (v : ℂ) = I * ((2 * π * v : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs, abs_mul, abs_two, show 2 * π * v / 2 = π * v by ring]

lemma sin_lower (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    2 * min v (1 - v) ≤ |Real.sin (π * v)| := by
  rcases le_total v (1 / 2) with hv | hv
  · have := Real.mul_le_sin (x := π * v) (by positivity) (by nlinarith [Real.pi_pos])
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))]
    have e : 2 / π * (π * v) = 2 * v := by field_simp
    rw [e] at this
    linarith [min_le_left v (1 - v)]
  · have := Real.mul_le_sin (x := π * (1 - v)) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hs : Real.sin (π * v) = Real.sin (π * (1 - v)) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [hs, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]))]
    have e : 2 / π * (π * (1 - v)) = 2 * (1 - v) := by field_simp
    rw [e] at this
    linarith [min_le_right v (1 - v)]

/-- pointwise bounds for a trigonometric polynomial -/
lemma trig_le (c : ℕ → ℂ) (N : ℕ) (v : ℝ) :
    ‖trig (Finset.range N) c v‖ ≤ ∑ n ∈ Finset.range N, ‖c n‖ := by
  unfold trig
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, show 2 * π * I * (n : ℂ) * v = ((2 * π * n * v : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma trig_le' (c : ℕ → ℂ) (N : ℕ) (hc0 : c 0 = 0) (hc1 : c 1 = 0)
    (hcN : ∀ n, N ≤ n → c n = 0) (v : ℝ) (h0 : 0 < v) (h1 : v < 1) :
    ‖trig (Finset.range N) c v‖ * (16 * min v (1 - v) ^ 2) ≤
      ∑ n ∈ Finset.range N, ‖D2 c n‖ := by
  set z := exp (2 * π * I * v)
  have hz1 : ‖z‖ = 1 := by
    simp only [z]
    rw [show 2 * π * I * (v : ℂ) = ((2 * π * v : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hz : ∀ n : ℕ, ‖z ^ n‖ = 1 := fun n => by rw [norm_pow, hz1, one_pow]
  have htrig : trig (Finset.range N) c v = ∑ n ∈ Finset.range N, c n * z ^ n := by
    unfold trig; refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_nat_mul]; congr 2; ring
  have hid := second_diff_identity c z N hc0 hc1 hcN
  have hnorm : ‖(1 - z) ^ 2‖ * ‖trig (Finset.range N) c v‖ ≤ ∑ n ∈ Finset.range N, ‖D2 c n‖ := by
    rw [← norm_mul, htrig, hid]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, hz, mul_one]
  have hlow : 16 * min v (1 - v) ^ 2 ≤ ‖(1 - z) ^ 2‖ := by
    rw [norm_pow, norm_one_sub_exp]
    have := sin_lower v h0.le h1.le
    have hm : 0 ≤ min v (1 - v) := le_min h0.le (by linarith)
    nlinarith
  calc ‖trig (Finset.range N) c v‖ * (16 * min v (1 - v) ^ 2)
      ≤ ‖trig (Finset.range N) c v‖ * ‖(1 - z) ^ 2‖ :=
        mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact hnorm

lemma integral_inv_sq (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∫ v in δ..(1 - δ), (1 / v ^ 2 + 1 / (1 - v) ^ 2) = 2 / δ - 2 / (1 - δ) := by
  have hderiv : ∀ v ∈ Set.uIcc δ (1 - δ),
      HasDerivAt (fun v : ℝ => -1 / v + 1 / (1 - v)) (1 / v ^ 2 + 1 / (1 - v) ^ 2) v := by
    intro v hv
    rw [Set.uIcc_of_le (by linarith)] at hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hv1 : 1 - v ≠ 0 := by linarith [hv.2]
    have h1 := (hasDerivAt_inv hv0).const_mul (-1)
    have h2 := ((hasDerivAt_id v).const_sub 1).inv hv1
    convert h1.add h2 using 1
    · funext x; simp [div_eq_mul_inv]
    · simp only [id]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have h1 : (1 : ℝ) - δ ≠ 0 := by linarith
    have h0 : δ ≠ 0 := hδ.ne'
    rw [show (1 : ℝ) - (1 - δ) = δ by ring]
    field_simp; ring
  · apply ContinuousOn.intervalIntegrable
    intro v hv
    rw [Set.uIcc_of_le (by linarith)] at hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hv1 : 1 - v ≠ 0 := by linarith [hv.2]
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero _ hv0
    have hv3 : (1 - v) ^ 2 ≠ 0 := pow_ne_zero _ hv1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := assumption)

/-- the `L¹` norm of a trigonometric polynomial via its second differences -/
lemma trig_L1 (c : ℕ → ℂ) (N : ℕ) (hc0 : c 0 = 0) (hc1 : c 1 = 0)
    (hcN : ∀ n, N ≤ n → c n = 0) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∫ v in (0 : ℝ)..1, ‖trig (Finset.range N) c v‖ ≤
      2 * δ * ∑ n ∈ Finset.range N, ‖c n‖ + (∑ n ∈ Finset.range N, ‖D2 c n‖) / (8 * δ) := by
  set S₀ := ∑ n ∈ Finset.range N, ‖c n‖
  set S₂ := ∑ n ∈ Finset.range N, ‖D2 c n‖
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcont : Continuous fun v => ‖trig (Finset.range N) c v‖ := (continuous_trig _ _).norm
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun v => ‖trig (Finset.range N) c v‖)
      MeasureTheory.volume a b := fun a b => hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 δ) (hint δ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint δ (1 - δ)) (hint (1 - δ) 1)]
  have e1 : ∫ v in (0 : ℝ)..δ, ‖trig (Finset.range N) c v‖ ≤ δ * S₀ := by
    have := intervalIntegral.integral_mono_on (a := 0) (b := δ) hδ.le (hint 0 δ)
      (intervalIntegrable_const (c := S₀))
      (fun v _ => trig_le c N v)
    simpa using this
  have e3 : ∫ v in (1 - δ)..1, ‖trig (Finset.range N) c v‖ ≤ δ * S₀ := by
    have := intervalIntegral.integral_mono_on (a := 1 - δ) (b := 1) (by linarith) (hint _ _)
      (intervalIntegrable_const (c := S₀))
      (fun v _ => trig_le c N v)
    simpa using this
  have e2 : ∫ v in δ..(1 - δ), ‖trig (Finset.range N) c v‖ ≤ S₂ / (8 * δ) := by
    have hmono := intervalIntegral.integral_mono_on (a := δ) (b := 1 - δ)
      (f := fun v => ‖trig (Finset.range N) c v‖)
      (g := fun v => S₂ / 16 * (1 / v ^ 2 + 1 / (1 - v) ^ 2)) (by linarith) (hint _ _) (by
        apply ContinuousOn.intervalIntegrable
        intro v hv
        rw [Set.uIcc_of_le (by linarith)] at hv
        have hv0 : v ≠ 0 := by linarith [hv.1]
        have hv1 : 1 - v ≠ 0 := by linarith [hv.2]
        have hv2 : v ^ 2 ≠ 0 := pow_ne_zero _ hv0
        have hv3 : (1 - v) ^ 2 ≠ 0 := pow_ne_zero _ hv1
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := assumption)) (by
        intro v hv
        have hv0 : 0 < v := by linarith [hv.1]
        have hv1 : v < 1 := by linarith [hv.2]
        have hb := trig_le' c N hc0 hc1 hcN v hv0 hv1
        have hm : 0 < min v (1 - v) := lt_min hv0 (by linarith)
        have hinv : 1 / min v (1 - v) ^ 2 ≤ 1 / v ^ 2 + 1 / (1 - v) ^ 2 := by
          rcases min_choice v (1 - v) with h | h <;> rw [h] <;>
            [have := one_div_nonneg.mpr (sq_nonneg (1 - v)); have := one_div_nonneg.mpr (sq_nonneg v)]
            <;> linarith
        have hpos : 0 < 16 * min v (1 - v) ^ 2 := by positivity
        have h1 : ‖trig (Finset.range N) c v‖ ≤ S₂ / (16 * min v (1 - v) ^ 2) := by
          rw [le_div_iff₀ hpos]; exact hb
        calc ‖trig (Finset.range N) c v‖ ≤ S₂ / (16 * min v (1 - v) ^ 2) := h1
          _ = S₂ / 16 * (1 / min v (1 - v) ^ 2) := by field_simp
          _ ≤ S₂ / 16 * (1 / v ^ 2 + 1 / (1 - v) ^ 2) :=
              mul_le_mul_of_nonneg_left hinv (by positivity))
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_sq δ hδ hδ2]
    have : 0 ≤ 2 / (1 - δ) := by apply div_nonneg <;> linarith
    calc S₂ / 16 * (2 / δ - 2 / (1 - δ)) ≤ S₂ / 16 * (2 / δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = S₂ / (8 * δ) := by field_simp; ring
  linarith

end IndA

namespace IndB

lemma fd_le (φ φ' : ℝ → ℝ) (x δ D : ℝ) (hδ : 0 ≤ δ)
    (hd : ∀ u ∈ Set.Icc x (x + δ), HasDerivAt φ (φ' u) u)
    (hD : ∀ u ∈ Set.Icc x (x + δ), |φ' u| ≤ D) : |φ (x + δ) - φ x| ≤ D * δ := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (f' := φ') (C := D)
    (fun u hu => (hd u hu).hasDerivWithinAt) (fun u hu => hD u (Set.Ico_subset_Icc_self hu))
    (x + δ) ⟨by linarith, le_rfl⟩
  simpa [Real.norm_eq_abs] using this

lemma sd_le (φ φ' φ'' : ℝ → ℝ) (x δ D : ℝ) (hδ : 0 ≤ δ)
    (hd : ∀ u ∈ Set.Icc x (x + 2 * δ), HasDerivAt φ (φ' u) u)
    (hd' : ∀ u ∈ Set.Icc x (x + 2 * δ), HasDerivAt φ' (φ'' u) u)
    (hD : ∀ u ∈ Set.Icc x (x + 2 * δ), |φ'' u| ≤ D) :
    |φ (x + 2 * δ) - 2 * φ (x + δ) + φ x| ≤ D * δ ^ 2 := by
  set ψ : ℝ → ℝ := fun s => φ (s + δ) - φ s
  set ψ' : ℝ → ℝ := fun s => φ' (s + δ) - φ' s
  have hψ : ∀ u ∈ Set.Icc x (x + δ), HasDerivAt ψ (ψ' u) u := by
    intro u hu
    have h1 := hd (u + δ) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 := hd u ⟨hu.1, by linarith [hu.2]⟩
    exact (h1.comp_add_const u δ).sub h2
  have hψb : ∀ u ∈ Set.Icc x (x + δ), |ψ' u| ≤ D * δ := by
    intro u hu
    exact fd_le φ' φ'' u δ D hδ (fun v hv => hd' v ⟨by linarith [hu.1, hv.1], by
      linarith [hu.2, hv.2]⟩) (fun v hv => hD v ⟨by linarith [hu.1, hv.1], by
      linarith [hu.2, hv.2]⟩)
  have := fd_le ψ ψ' x δ (D * δ) hδ hψ hψb
  have e : φ (x + 2 * δ) - 2 * φ (x + δ) + φ x = ψ (x + δ) - ψ x := by
    simp only [ψ]; ring_nf
  rw [e]
  calc |ψ (x + δ) - ψ x| ≤ D * δ * δ := this
    _ = D * δ ^ 2 := by ring

/-- `g(x) = e^{2πx}/x` and its first two derivatives -/
noncomputable def g0 (x : ℝ) : ℝ := Real.exp (2 * π * x) / x
noncomputable def g1 (x : ℝ) : ℝ := Real.exp (2 * π * x) * (2 * π / x - 1 / x ^ 2)
noncomputable def g2 (x : ℝ) : ℝ :=
  Real.exp (2 * π * x) * (4 * π ^ 2 / x - 4 * π / x ^ 2 + 2 / x ^ 3)

lemma hasDerivAt_g0 (x : ℝ) (hx : x ≠ 0) : HasDerivAt g0 (g1 x) x := by
  have h1 := ((hasDerivAt_id x).const_mul (2 * π)).exp
  have h2 := h1.div (hasDerivAt_id x) hx
  convert h2 using 1
  · funext y; simp [g0]
  · simp only [g1, id]; field_simp

lemma hasDerivAt_g1 (x : ℝ) (hx : x ≠ 0) : HasDerivAt g1 (g2 x) x := by
  have h1 := ((hasDerivAt_id x).const_mul (2 * π)).exp
  have h3 : HasDerivAt (fun y : ℝ => 2 * π / y - 1 / y ^ 2)
      (-(2 * π) / x ^ 2 + 2 / x ^ 3) x := by
    have a := ((hasDerivAt_id x).inv hx).const_mul (2 * π)
    have b := (hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)
    convert a.sub b using 1
    · funext y; simp [div_eq_mul_inv]
    · simp only [id]; field_simp; ring
  have := h1.mul h3
  exact this.congr_deriv (by simp only [g2, id]; field_simp; ring)

/-- the uniform bound for `g`, `g'`, `g''` on `[1/4, 3]` -/
noncomputable def Gc : ℝ := Real.exp (6 * π) * (16 * π ^ 2 + 64 * π + 128)

lemma g_bounds (x : ℝ) (hx : x ∈ Set.Icc (1 / 4 : ℝ) 3) :
    |g0 x| ≤ Gc ∧ |g1 x| ≤ Gc ∧ |g2 x| ≤ Gc := by
  obtain ⟨h1, h2⟩ := hx
  have hx0 : 0 < x := by linarith
  have hE : Real.exp (2 * π * x) ≤ Real.exp (6 * π) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hE0 : 0 < Real.exp (2 * π * x) := Real.exp_pos _
  have hi1 : 1 / x ≤ 4 := by rw [div_le_iff₀ hx0]; linarith
  have hi2 : 1 / x ^ 2 ≤ 16 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hi3 : 1 / x ^ 3 ≤ 64 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg x, mul_pos hx0 hx0]
  have hp := Real.pi_pos
  have hpi : 3 < π := Real.pi_gt_three
  have hi1' : 0 ≤ 1 / x := by positivity
  have hi2' : 0 ≤ 1 / x ^ 2 := by positivity
  have hi3' : 0 ≤ 1 / x ^ 3 := by positivity
  have habs : ∀ a b : ℝ, 0 ≤ b → |a| ≤ b → b ≤ (16 * π ^ 2 + 64 * π + 128) →
      |Real.exp (2 * π * x) * a| ≤ Gc := by
    intro a b hb hab hb'
    rw [abs_mul, abs_of_pos hE0, Gc]
    exact mul_le_mul hE (hab.trans hb') (abs_nonneg _) (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · have : g0 x = Real.exp (2 * π * x) * (1 / x) := by simp [g0, div_eq_mul_inv]
    rw [this]
    refine habs _ 4 (by norm_num : (0:ℝ) ≤ 4) (by rw [abs_of_nonneg hi1']; exact hi1) (by nlinarith)
  · refine habs _ (2 * π * 4 + 16) (by positivity) ?_ (by nlinarith)
    have e : 2 * π / x - 1 / x ^ 2 = 2 * π * (1 / x) - 1 / x ^ 2 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg hi2']
    nlinarith
  · refine habs _ (4 * π ^ 2 * 4 + 4 * π * 16 + 2 * 64) (by positivity) ?_ (by nlinarith)
    have e : 4 * π ^ 2 / x - 4 * π / x ^ 2 + 2 / x ^ 3 =
        4 * π ^ 2 * (1 / x) - 4 * π * (1 / x ^ 2) + 2 * (1 / x ^ 3) := by ring
    rw [e]
    have t1 := abs_add_le (4 * π ^ 2 * (1 / x) - 4 * π * (1 / x ^ 2)) (2 * (1 / x ^ 3))
    have t2 := abs_sub (4 * π ^ 2 * (1 / x)) (4 * π * (1 / x ^ 2))
    have a1 : |4 * π ^ 2 * (1 / x)| = 4 * π ^ 2 * (1 / x) := abs_of_nonneg (by positivity)
    have a2 : |4 * π * (1 / x ^ 2)| = 4 * π * (1 / x ^ 2) := abs_of_nonneg (by positivity)
    have a3 : |2 * (1 / x ^ 3)| = 2 * (1 / x ^ 3) := abs_of_nonneg (by positivity)
    nlinarith

lemma hasDerivAt_g0' (x : ℝ) (hx : x ∈ Set.Icc (1 / 4 : ℝ) 3) : HasDerivAt g0 (g1 x) x :=
  hasDerivAt_g0 x (by linarith [hx.1])

lemma hasDerivAt_g1' (x : ℝ) (hx : x ∈ Set.Icc (1 / 4 : ℝ) 3) : HasDerivAt g1 (g2 x) x :=
  hasDerivAt_g1 x (by linarith [hx.1])

section Cutoff

variable (w : ℝ → ℝ) (hw : IsCutoff w)
include hw

lemma w_diff : Differentiable ℝ w ∧ Differentiable ℝ (deriv w) ∧ Continuous (deriv w) ∧
    Continuous (deriv (deriv w)) := by
  have h1 : ContDiff ℝ 3 w := hw.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  refine ⟨h1.differentiable (by norm_num), ?_, ?_, ?_⟩
  · have := h1.iterate_deriv' 2 1
    simpa using this.differentiable (by norm_num)
  · have := h1.iterate_deriv' 2 1
    simpa using this.continuous
  · have := h1.iterate_deriv' 1 2
    simpa using this.continuous

lemma w_bounds : ∃ A₁ A₂ : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 3,
    |deriv w x| ≤ A₁ ∧ |deriv (deriv w) x| ≤ A₂ := by
  obtain ⟨-, -, h1, h2⟩ := w_diff w hw
  obtain ⟨A₁, hA₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    h1.continuousOn
  obtain ⟨A₂, hA₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    h2.continuousOn
  refine ⟨max A₁ 0, max A₂ 0, le_max_right _ _, le_max_right _ _, fun x hx => ⟨?_, ?_⟩⟩
  · exact (hA₁ x hx).trans (le_max_left _ _)
  · exact (hA₂ x hx).trans (le_max_left _ _)

/-- the weight `(w(x/c) - w(x)) e^{2πx}/x` -/
noncomputable def Hc (c x : ℝ) : ℝ := (w (x / c) - w x) * g0 x

omit hw in
lemma Hc_def (c x : ℝ) : Hc w c x = (w (x / c) - w x) * g0 x := rfl

lemma u_zero (c : ℝ) (hc : 1 ≤ c ∧ c ≤ 2) (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1 / 2 ∨ 2 ≤ x) :
    w (x / c) - w x = 0 := by
  have hc0 : 0 < c := by linarith
  rcases h with h | h
  · have h1 : x / c ≤ x := div_le_self hx hc.1
    rw [hw.2.2.1 (x / c) (by positivity) (by linarith), hw.2.2.1 x hx h, sub_self]
  · have h1 : 1 ≤ x / c := by rw [le_div_iff₀ hc0]; linarith
    rw [hw.2.2.2 (x / c) h1, hw.2.2.2 x (by linarith), sub_self]

lemma u_abs (c : ℝ) (hc : 1 ≤ c ∧ c ≤ 2) (x : ℝ) (hx : 0 ≤ x) : |w (x / c) - w x| ≤ 1 := by
  have hc0 : 0 < c := by linarith
  have a := hw.2.1 (x / c) (by positivity)
  have b := hw.2.1 x hx
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma Hc_abs (c : ℝ) (hc : 1 ≤ c ∧ c ≤ 2) (x : ℝ) (hx : 0 ≤ x) : |Hc w c x| ≤ Gc := by
  rw [Hc_def]
  by_cases h : x ≤ 1 / 2 ∨ 2 ≤ x
  · rw [u_zero w hw c hc x hx h, zero_mul, abs_zero]
    unfold Gc; positivity
  · push_neg at h
    rw [abs_mul]
    have := (g_bounds x ⟨by linarith, by linarith⟩).1
    have := u_abs w hw c hc x hx
    nlinarith [abs_nonneg (g0 x), abs_nonneg (w (x / c) - w x)]

lemma Hc_sd (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hA : ∀ x ∈ Set.Icc (0 : ℝ) 3, |deriv w x| ≤ A₁ ∧ |deriv (deriv w) x| ≤ A₂)
    (c : ℝ) (hc : 1 ≤ c ∧ c ≤ 2) (x δ : ℝ) (hx : 0 ≤ x) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    |Hc w c (x + 2 * δ) - 2 * Hc w c (x + δ) + Hc w c x| ≤ Gc * (2 * A₂ + 4 * A₁ + 1) * δ ^ 2 := by
  have hc0 : 0 < c := by linarith
  have hG : 0 ≤ Gc := by unfold Gc; positivity
  by_cases hcase : x + 2 * δ ≤ 1 / 2 ∨ 2 ≤ x
  · have z0 := u_zero w hw c hc x hx (by rcases hcase with h | h <;> [left; right] <;> linarith)
    have z1 := u_zero w hw c hc (x + δ) (by linarith)
      (by rcases hcase with h | h <;> [left; right] <;> linarith)
    have z2 := u_zero w hw c hc (x + 2 * δ) (by linarith)
      (by rcases hcase with h | h <;> [left; right] <;> linarith)
    simp only [Hc_def, z0, z1, z2, zero_mul, mul_zero, sub_zero, add_zero, abs_zero]
    positivity
  push_neg at hcase
  obtain ⟨hc1, hc2⟩ := hcase
  have hI : ∀ u ∈ Set.Icc x (x + 2 * δ), u ∈ Set.Icc (1 / 4 : ℝ) 3 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨hdw, hdw', -, -⟩ := w_diff w hw
  set u : ℝ → ℝ := fun y => w (y / c) - w y
  set u' : ℝ → ℝ := fun y => deriv w (y / c) / c - deriv w y
  set u'' : ℝ → ℝ := fun y => deriv (deriv w) (y / c) / c ^ 2 - deriv (deriv w) y
  have hu : ∀ y, HasDerivAt u (u' y) y := by
    intro y
    have a := ((hdw (y / c)).hasDerivAt).comp y ((hasDerivAt_id y).div_const c)
    have b := (hdw y).hasDerivAt
    exact (a.sub b).congr_deriv (by simp [u', div_eq_mul_inv])
  have hu' : ∀ y, HasDerivAt u' (u'' y) y := by
    intro y
    have a := (((hdw' (y / c)).hasDerivAt).comp y ((hasDerivAt_id y).div_const c)).div_const c
    have b := (hdw' y).hasDerivAt
    exact (a.sub b).congr_deriv (by simp only [u'', id]; field_simp)
  have hJ : ∀ y ∈ Set.Icc x (x + 2 * δ), y / c ∈ Set.Icc (0 : ℝ) 3 ∧ y ∈ Set.Icc (0 : ℝ) 3 :=
    fun y hy => ⟨⟨by have := (hI y hy).1; positivity,
      by rw [div_le_iff₀ hc0]; nlinarith [(hI y hy).2]⟩,
      ⟨by linarith [(hI y hy).1], (hI y hy).2⟩⟩
  have hu'b : ∀ y ∈ Set.Icc x (x + 2 * δ), |u' y| ≤ 2 * A₁ := by
    intro y hy
    obtain ⟨h1, h2⟩ := hJ y hy
    have a := (hA _ h1).1
    have b := (hA _ h2).1
    simp only [u']
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos hc0]
    have : |deriv w (y / c)| / c ≤ A₁ := by rw [div_le_iff₀ hc0]; nlinarith
    linarith
  have hu''b : ∀ y ∈ Set.Icc x (x + 2 * δ), |u'' y| ≤ 2 * A₂ := by
    intro y hy
    obtain ⟨h1, h2⟩ := hJ y hy
    have a := (hA _ h1).2
    have b := (hA _ h2).2
    simp only [u'']
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < c ^ 2)]
    have : |deriv (deriv w) (y / c)| / c ^ 2 ≤ A₂ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ c ^ 2 by nlinarith) hA₂]
    linarith
  have sdu := sd_le u u' u'' x δ (2 * A₂) hδ.le (fun y _ => hu y) (fun y _ => hu' y) hu''b
  have fdu := fd_le u u' x δ (2 * A₁) hδ.le (fun y _ => hu y)
    (fun y hy => hu'b y ⟨hy.1, by linarith [hy.2]⟩)
  have sdg := sd_le g0 g1 g2 x δ Gc hδ.le (fun y hy => hasDerivAt_g0' y (hI y hy))
    (fun y hy => hasDerivAt_g1' y (hI y hy)) (fun y hy => (g_bounds y (hI y hy)).2.2)
  have fdg := fd_le g0 g1 (x + δ) δ Gc hδ.le
    (fun y hy => hasDerivAt_g0' y (hI y ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    (fun y hy => (g_bounds y (hI y ⟨by linarith [hy.1], by linarith [hy.2]⟩)).2.1)
  have hg2 := (g_bounds (x + 2 * δ) (hI _ ⟨by linarith, le_rfl⟩)).1
  have hu0 := u_abs w hw c hc x hx
  have e : Hc w c (x + 2 * δ) - 2 * Hc w c (x + δ) + Hc w c x =
      (u (x + 2 * δ) - 2 * u (x + δ) + u x) * g0 (x + 2 * δ) +
        2 * (u (x + δ) - u x) * (g0 (x + δ + δ) - g0 (x + δ)) +
        u x * (g0 (x + 2 * δ) - 2 * g0 (x + δ) + g0 x) := by
    simp only [Hc_def, u, show x + δ + δ = x + 2 * δ by ring]; ring
  rw [e]
  have t1 : |(u (x + 2 * δ) - 2 * u (x + δ) + u x) * g0 (x + 2 * δ)| ≤ 2 * A₂ * δ ^ 2 * Gc := by
    rw [abs_mul]; exact mul_le_mul sdu hg2 (abs_nonneg _) (by positivity)
  have t2 : |2 * (u (x + δ) - u x) * (g0 (x + δ + δ) - g0 (x + δ))| ≤ 2 * (2 * A₁ * δ) * (Gc * δ) := by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left fdu (by norm_num)) fdg (abs_nonneg _) (by positivity)
  have t3 : |u x * (g0 (x + 2 * δ) - 2 * g0 (x + δ) + g0 x)| ≤ 1 * (Gc * δ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hu0 sdg (abs_nonneg _) (by norm_num)
  calc _ ≤ |(u (x + 2 * δ) - 2 * u (x + δ) + u x) * g0 (x + 2 * δ) +
        2 * (u (x + δ) - u x) * (g0 (x + δ + δ) - g0 (x + δ))| +
        |u x * (g0 (x + 2 * δ) - 2 * g0 (x + δ) + g0 x)| := abs_add_le _ _
    _ ≤ (|(u (x + 2 * δ) - 2 * u (x + δ) + u x) * g0 (x + 2 * δ)| +
        |2 * (u (x + δ) - u x) * (g0 (x + δ + δ) - g0 (x + δ))|) +
        |u x * (g0 (x + 2 * δ) - 2 * g0 (x + δ) + g0 x)| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by nlinarith

end Cutoff

end IndB

namespace IndB
open IndA

variable {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (hw : IsCutoff w)
include hw

/-- **smooth block bound**: `Σ (a_n/n) (w(n/(cV)) - w(n/V)) e(nt)` is bounded uniformly in
`V ≥ 8`, `c ∈ [1, 2]` and `t`. -/
lemma block_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ V c t : ℝ, 8 ≤ V → 1 ≤ c → c ≤ 2 →
    ‖∑ n ∈ Finset.range (⌈2 * V⌉₊ + 1), coeffF F n / n *
      (((w (n / V / c) - w (n / V)) : ℝ) : ℂ) * exp (2 * π * I * n * t)‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := cusp_bound F
  obtain ⟨A₁, A₂, hA₁, hA₂, hA⟩ := w_bounds w hw
  have hG : 0 ≤ Gc := by unfold Gc; positivity
  set K := Gc * (2 * A₂ + 4 * A₁ + 1)
  have hK : 0 ≤ K := by positivity
  refine ⟨C * (6 * Gc + 3 * K / 8), by positivity, fun V c t hV hc1 hc2 => ?_⟩
  have hV0 : 0 < V := by linarith
  set N₀ := ⌈2 * V⌉₊ + 1
  have hN₀ : (N₀ : ℝ) ≤ 2 * V + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * V by positivity)
    simp only [N₀]; push_cast; linarith
  set cc : ℕ → ℂ := fun n => ((Hc w c (n / V) / V : ℝ) : ℂ)
  have hcc0 : cc 0 = 0 := by
    simp [cc, Hc_def]
  have hcc1 : cc 1 = 0 := by
    simp only [cc, Hc_def]
    rw [u_zero w hw c ⟨hc1, hc2⟩ _ (by positivity) (Or.inl (by
      rw [Nat.cast_one, div_le_iff₀ hV0]; linarith))]
    simp
  have hccN : ∀ n, N₀ ≤ n → cc n = 0 := by
    intro n hn
    have hn' : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
    have h2V : 2 ≤ (n : ℝ) / V := by
      rw [le_div_iff₀ hV0]
      have := Nat.le_ceil (2 * V)
      simp only [N₀] at hn'; push_cast at hn'; linarith
    simp only [cc, Hc_def]
    rw [u_zero w hw c ⟨hc1, hc2⟩ _ (by positivity) (Or.inr h2V)]
    simp
  -- rewrite the block
  have hterm : ∀ n ∈ Finset.range N₀, coeffF F n / n * (((w (n / V / c) - w (n / V)) : ℝ) : ℂ) *
      exp (2 * π * I * n * t) =
      cc n * coeffF F n * Real.exp (-(2 * π * n * (1 / V))) * exp (2 * π * I * n * t) := by
    intro n _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hcc0]; simp
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have e : Real.exp (2 * π * (n / V)) * Real.exp (-(2 * π * n * (1 / V))) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hr : Hc w c (n / V) / V * Real.exp (-(2 * π * n * (1 / V))) =
        (w (n / V / c) - w (n / V)) / n := by
      rw [Hc_def, g0]
      calc (w (n / V / c) - w (n / V)) * (Real.exp (2 * π * (n / V)) / (n / V)) / V *
            Real.exp (-(2 * π * n * (1 / V)))
          = (w (n / V / c) - w (n / V)) *
              (Real.exp (2 * π * (n / V)) * Real.exp (-(2 * π * n * (1 / V)))) / n := by
            field_simp
        _ = _ := by rw [e, mul_one]
    have h2 : cc n * coeffF F n * ((Real.exp (-(2 * π * n * (1 / V))) : ℝ) : ℂ) =
        coeffF F n * ((Hc w c (n / V) / V * Real.exp (-(2 * π * n * (1 / V))) : ℝ) : ℂ) := by
      simp only [cc]; push_cast; ring
    rw [h2, hr]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  have hy : (0 : ℝ) < 1 / V := by positivity
  refine (block_le F C hC0 hC _ cc (1 / V) hy t).trans ?_
  have hL1 := trig_L1 cc N₀ hcc0 hcc1 hccN (1 / V) hy (by rw [div_le_iff₀ hV0]; linarith)
  have hS₀ : ∑ n ∈ Finset.range N₀, ‖cc n‖ ≤ 3 * Gc := by
    calc ∑ n ∈ Finset.range N₀, ‖cc n‖ ≤ ∑ _n ∈ Finset.range N₀, Gc / V := by
          refine Finset.sum_le_sum fun n _ => ?_
          simp only [cc, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hV0]
          exact div_le_div_of_nonneg_right (Hc_abs w hw c ⟨hc1, hc2⟩ _ (by positivity)) hV0.le
      _ = N₀ * (Gc / V) := by simp
      _ ≤ (2 * V + 2) * (Gc / V) := by gcongr
      _ ≤ 3 * Gc := by
          rw [mul_div_assoc', div_le_iff₀ hV0]; nlinarith
  have hS₂ : ∑ n ∈ Finset.range N₀, ‖D2 cc n‖ ≤ 3 * K / V ^ 2 := by
    calc ∑ n ∈ Finset.range N₀, ‖D2 cc n‖ ≤ ∑ _n ∈ Finset.range N₀, K * (1 / V) ^ 2 / V := by
          refine Finset.sum_le_sum fun n _ => ?_
          have h := Hc_sd w hw A₁ A₂ hA₁ hA₂ hA c ⟨hc1, hc2⟩ ((n : ℝ) / V) (1 / V)
            (by positivity) hy (by rw [div_le_iff₀ hV0]; linarith)
          have e1 : ((n + 2 : ℕ) : ℝ) / V = n / V + 2 * (1 / V) := by push_cast; ring
          have e2 : ((n + 1 : ℕ) : ℝ) / V = n / V + 1 / V := by push_cast; ring
          simp only [D2, cc]
          rw [e1, e2]
          have : ((Hc w c (n / V + 2 * (1 / V)) / V : ℝ) : ℂ) -
              2 * ((Hc w c (n / V + 1 / V) / V : ℝ) : ℂ) + ((Hc w c (n / V) / V : ℝ) : ℂ) =
              (((Hc w c (n / V + 2 * (1 / V)) - 2 * Hc w c (n / V + 1 / V) +
                Hc w c (n / V)) / V : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hV0]
          exact div_le_div_of_nonneg_right h hV0.le
      _ = N₀ * (K * (1 / V) ^ 2 / V) := by simp
      _ ≤ (2 * V + 2) * (K * (1 / V) ^ 2 / V) := by gcongr
      _ ≤ 3 * K / V ^ 2 := by
          have : (2 * V + 2) * (K * (1 / V) ^ 2 / V) = (2 + 2 / V) * K / V ^ 2 := by
            field_simp
          rw [this]
          gcongr
          have : 2 / V ≤ 1 := by rw [div_le_iff₀ hV0]; linarith
          linarith
  calc C / (1 / V) * ∫ v in (0 : ℝ)..1, ‖trig (Finset.range N₀) cc v‖
      ≤ C / (1 / V) * (2 * (1 / V) * (3 * Gc) + 3 * K / V ^ 2 / (8 * (1 / V))) := by
        refine mul_le_mul_of_nonneg_left (hL1.trans ?_) (by positivity)
        gcongr
    _ = C * (6 * Gc + 3 * K / 8) := by field_simp; ring

end IndB

namespace IndB

lemma sum_roots (p : ℕ) (hp : 0 < p) (n : ℕ) :
    ∑ l ∈ Finset.range p, exp (2 * π * I * n * (l / p : ℝ)) = if p ∣ n then (p : ℂ) else 0 := by
  set z := exp (2 * π * I * n / p)
  have hz : ∀ l : ℕ, exp (2 * π * I * n * (l / p : ℝ)) = z ^ l := by
    intro l; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hz]
  have hzp : z ^ p = 1 := by
    rw [← Complex.exp_nat_mul]
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [show (p : ℂ) * (2 * π * I * n / p) = n * (2 * π * I) by field_simp]
    exact Complex.exp_nat_mul_two_pi_mul_I n
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have : z = 1 := by
      simp only [z]
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [show 2 * π * I * ((p * k : ℕ) : ℂ) / p = k * (2 * π * I) by push_cast; field_simp]
      exact Complex.exp_nat_mul_two_pi_mul_I k
    simp [this]
  · have hz1 : z ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have : (n : ℂ) = m * p := by
        have := hm; field_simp at this
        linear_combination this
      have hn : (n : ℤ) = m * p := by exact_mod_cast this
      apply h
      have : (p : ℤ) ∣ n := ⟨m, by rw [hn]; ring⟩
      exact_mod_cast this
    rw [geom_sum_eq hz1, hzp, sub_self, zero_div]

end IndB

namespace IndB

variable {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (hw : IsCutoff w)
include hw

/-- the block with the multiples of `p` removed -/
lemma block_bound_p : ∃ B : ℝ, 0 ≤ B ∧ ∀ V c t : ℝ, 8 ≤ V → 1 ≤ c → c ≤ 2 → ∀ p : ℕ, 0 < p →
    ‖∑ n ∈ (Finset.range (⌈2 * V⌉₊ + 1)).filter (fun n => ¬ p ∣ n), coeffF F n / n *
      (((w (n / V / c) - w (n / V)) : ℝ) : ℂ) * exp (2 * π * I * n * t)‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := block_bound F w hw
  refine ⟨2 * B, by positivity, fun V c t hV hc1 hc2 p hp => ?_⟩
  set s := Finset.range (⌈2 * V⌉₊ + 1)
  set x : ℕ → ℂ := fun n => coeffF F n / n * (((w (n / V / c) - w (n / V)) : ℝ) : ℂ)
  set S : ℝ → ℂ := fun t => ∑ n ∈ s, x n * exp (2 * π * I * n * t)
  have hS : ∀ t, ‖S t‖ ≤ B := fun t => hB V c t hV hc1 hc2
  have hsplit : ∑ n ∈ s.filter (fun n => ¬ p ∣ n), x n * exp (2 * π * I * n * t) =
      S t - (1 / p : ℂ) * ∑ l ∈ Finset.range p, S (t + l / p) := by
    have h1 : (1 / p : ℂ) * ∑ l ∈ Finset.range p, S (t + l / p) =
        ∑ n ∈ s.filter (fun n => p ∣ n), x n * exp (2 * π * I * n * t) := by
      simp only [S]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      have e : ∀ l : ℕ, x n * exp (2 * π * I * n * ((t + l / p : ℝ) : ℂ)) =
          x n * exp (2 * π * I * n * t) * exp (2 * π * I * n * (l / p : ℝ)) := by
        intro l
        simp only [x]
        rw [show 2 * π * I * (n : ℂ) * ((t + l / p : ℝ) : ℂ) =
          2 * π * I * n * t + 2 * π * I * n * ((l / p : ℝ) : ℂ) by push_cast; ring, Complex.exp_add]
        ring
      simp_rw [e, ← Finset.mul_sum, sum_roots p hp n]
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      split_ifs <;> [field_simp; simp]
    rw [h1]
    have := Finset.sum_filter_add_sum_filter_not s (fun n => p ∣ n)
      (fun n => x n * exp (2 * π * I * n * t))
    simp only [S]
    rw [← this]
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have h2 : ‖(1 / p : ℂ) * ∑ l ∈ Finset.range p, S (t + l / p)‖ ≤ B := by
    rw [norm_mul]
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    calc ‖(1 / p : ℂ)‖ * ‖∑ l ∈ Finset.range p, S (t + l / p)‖ ≤ (1 / p) * (p * B) := by
          gcongr
          · simp [abs_of_pos hp']
          · refine (norm_sum_le _ _).trans ?_
            calc ∑ l ∈ Finset.range p, ‖S (t + l / p)‖ ≤ ∑ _l ∈ Finset.range p, B :=
                  Finset.sum_le_sum fun l _ => hS _
              _ = p * B := by simp
      _ = B := by field_simp
  linarith [hS t]

end IndB

namespace IndC
open ComplexConjugate

variable {q : ℕ} [NeZero q]

lemma psi_nat (b : ZMod q) (n : ℕ) :
    ZMod.stdAddChar (b * (n : ZMod q)) = exp (2 * π * I * n * ((b.val : ℝ) / q)) := by
  have : b * (n : ZMod q) = ((b.val * n : ℕ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  congr 1; push_cast; ring

/-- orthogonality of the additive characters -/
lemma sum_psi (k : ZMod q) :
    ∑ b : ZMod q, ZMod.stdAddChar (b * k) = if k = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  split_ifs <;> simp

lemma psi_mul_conj (b x y : ZMod q) :
    ZMod.stdAddChar (b * x) * conj (ZMod.stdAddChar (b * y)) = ZMod.stdAddChar (b * (x - y)) := by
  rw [Lemma2Aux.conj_stdAddChar, ← AddChar.map_add_eq_mul]
  congr 1; ring

/-- a general orthogonality statement for two families of frequencies -/
lemma ortho {ι κ : Type*} (I : Finset ι) (J : Finset κ) (γ : ι → ℂ) (γ' : κ → ℂ)
    (f : ι → ZMod q) (f' : κ → ZMod q) (h : ∀ i ∈ I, ∀ k ∈ J, f i ≠ f' k) :
    ∑ b : ZMod q, (∑ i ∈ I, γ i * ZMod.stdAddChar (b * f i)) *
      conj (∑ k ∈ J, γ' k * ZMod.stdAddChar (b * f' k)) = 0 := by
  simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have e : ∀ b : ZMod q, γ i * ZMod.stdAddChar (b * f i) * (conj (γ' k) *
      conj (ZMod.stdAddChar (b * f' k))) =
      γ i * conj (γ' k) * ZMod.stdAddChar (b * (f i - f' k)) := by
    intro b; rw [← psi_mul_conj]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, sum_psi, if_neg (sub_ne_zero.mpr (h i hi k hk)), mul_zero]

/-- Parseval for frequencies distinct modulo `q` -/
lemma parseval {ι : Type*} (I : Finset ι) (γ : ι → ℂ) (f : ι → ZMod q)
    (hf : Set.InjOn f I) :
    ∑ b : ZMod q, ‖∑ i ∈ I, γ i * ZMod.stdAddChar (b * f i)‖ ^ 2 =
      q * ∑ i ∈ I, ‖γ i‖ ^ 2 := by
  have hc : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, hc]
  simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  have e : ∀ k b, γ i * ZMod.stdAddChar (b * f i) * (conj (γ k) *
      conj (ZMod.stdAddChar (b * f k))) =
      γ i * conj (γ k) * ZMod.stdAddChar (b * (f i - f k)) := by
    intro k b; rw [← psi_mul_conj]; ring
  simp_rw [e, ← Finset.mul_sum, sum_psi]
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro k hk hki
    rw [if_neg (sub_ne_zero.mpr fun h => hki (hf hi hk h).symm), mul_zero]
  · intro h; exact absurd hi h

end IndC

namespace IndC

variable {M : ℕ} [NeZero M] (F : Newform M 2)

/-- the mean square of `a_n/n` over dyadic ranges -/
lemma ms_bound : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ K : ℕ,
    ∑ n ∈ Finset.range (2 ^ K), ‖coeffF F n / n‖ ^ 2 ≤ C₁ * (K + 1) := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods
    (k := 2) F.toCuspForm one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map M)
  have hC0 : 0 ≤ C := by
    have := hC 1
    simp at this
    nlinarith [norm_nonneg ((qExpansion 1 F.toCuspForm).coeff 0)]
  refine ⟨4 * C, by positivity, fun K => ?_⟩
  induction K with
  | zero => simp; positivity
  | succ K ih =>
    rw [← Finset.sum_range_add_sum_Ico _ (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K))]
    have h2 : ∑ n ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), ‖coeffF F n / n‖ ^ 2 ≤ 4 * C := by
      calc ∑ n ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), ‖coeffF F n / n‖ ^ 2
          ≤ ∑ n ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), ‖coeffF F n‖ ^ 2 / (4 : ℝ) ^ K := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : (2 : ℝ) ^ K ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
            have hpos : (0 : ℝ) < 2 ^ K := by positivity
            rw [norm_div, Complex.norm_natCast, div_pow, show (4 : ℝ) ^ K = ((2 : ℝ) ^ K) ^ 2 by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ hpos.le hn1 2)
        _ ≤ (∑ n ∈ Finset.range (2 ^ (K + 1)), ‖coeffF F n‖ ^ 2) / (4 : ℝ) ^ K := by
            rw [← Finset.sum_div]
            gcongr
            exact fun n hn => Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
        _ ≤ C * ((2 ^ (K + 1) : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ K := by
            gcongr
            exact_mod_cast hC (2 ^ (K + 1))
        _ = 4 * C := by
            push_cast
            rw [show ((2 : ℝ) ^ (K + 1)) ^ 2 = 4 * 4 ^ K by
              rw [← pow_mul, show (K + 1) * 2 = 2 * K + 2 by ring, pow_add, pow_mul]; norm_num; ring]
            field_simp
    push_cast at ih ⊢
    linarith

end IndC

namespace IndC

open ComplexConjugate in
/-- almost orthogonality: families orthogonal beyond distance `3` -/
lemma almost_ortho {q : ℕ} [NeZero q] (L : ℕ) (K : ℕ → ZMod q → ℂ) (A : ℕ → ℝ)
    (hA : ∀ l ∈ Finset.range (L + 1), ∑ b : ZMod q, ‖K l b‖ ^ 2 ≤ A l)
    (horth : ∀ l ∈ Finset.range (L + 1), ∀ l' ∈ Finset.range (L + 1), l + 3 ≤ l' →
      ∑ b : ZMod q, K l b * conj (K l' b) = 0) :
    ∑ b : ZMod q, ‖∑ l ∈ Finset.range (L + 1), K l b‖ ^ 2 ≤
      5 * ∑ l ∈ Finset.range (L + 1), A l := by
  set R := Finset.range (L + 1)
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * conj z).re := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hexp : ∀ b : ZMod q, ‖∑ l ∈ R, K l b‖ ^ 2 =
      ∑ l ∈ R, ∑ l' ∈ R, (K l b * conj (K l' b)).re := by
    intro b
    rw [hsq, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => Complex.re_sum _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm]
  have hpair : ∀ l ∈ R, ∀ l' ∈ R, (∑ b : ZMod q, (K l b * conj (K l' b)).re) ≤
      if l + 3 ≤ l' ∨ l' + 3 ≤ l then 0 else (A l + A l') / 2 := by
    intro l hl l' hl'
    split_ifs with h
    · rw [← Complex.re_sum]
      rcases h with h | h
      · rw [horth l hl l' hl' h]; simp
      · have := congrArg conj (horth l' hl' l hl h)
        rw [map_sum, map_zero] at this
        have e : ∑ b : ZMod q, K l b * conj (K l' b) = ∑ b : ZMod q, conj (K l' b * conj (K l b)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_mul, Complex.conj_conj, mul_comm]
        rw [e, this]; simp
    · have h1 : ∀ b, (K l b * conj (K l' b)).re ≤ (‖K l b‖ ^ 2 + ‖K l' b‖ ^ 2) / 2 := by
        intro b
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖K l b‖ - ‖K l' b‖)]
      calc ∑ b : ZMod q, (K l b * conj (K l' b)).re
          ≤ ∑ b : ZMod q, (‖K l b‖ ^ 2 + ‖K l' b‖ ^ 2) / 2 := Finset.sum_le_sum fun b _ => h1 b
        _ = ((∑ b : ZMod q, ‖K l b‖ ^ 2) + ∑ b : ZMod q, ‖K l' b‖ ^ 2) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ ≤ (A l + A l') / 2 := by linarith [hA l hl, hA l' hl']
  have hA0 : ∀ l ∈ R, 0 ≤ A l := fun l hl =>
    le_trans (Finset.sum_nonneg fun _ _ => by positivity) (hA l hl)
  set c : ℕ → ℕ → ℝ := fun l l' => if l + 3 ≤ l' ∨ l' + 3 ≤ l then 0 else 1
  have hc : ∀ l l', c l l' = c l' l := fun l l' => by
    simp only [c]; congr 1; exact propext or_comm
  calc ∑ l ∈ R, ∑ l' ∈ R, ∑ b : ZMod q, (K l b * conj (K l' b)).re
      ≤ ∑ l ∈ R, ∑ l' ∈ R, c l l' * ((A l + A l') / 2) := by
        refine Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun l' hl' => ?_
        refine (hpair l hl l' hl').trans (le_of_eq ?_)
        simp only [c]; split_ifs <;> ring
    _ = ∑ l ∈ R, ∑ l' ∈ R, c l l' * A l := by
        have e : ∀ l l', c l l' * ((A l + A l') / 2) = c l l' * A l / 2 + c l l' * A l' / 2 := by
          intro l l'; ring
        simp_rw [e, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun l l' => c l l' * A l' / 2)]
        simp_rw [hc]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [hc]; ring
    _ ≤ ∑ l ∈ R, 5 * A l := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hA0 l hl)
        calc ∑ l' ∈ R, c l l' ≤ ∑ l' ∈ Finset.Icc (l - 2) (l + 2), (1 : ℝ) := by
              rw [← Finset.sum_filter_add_sum_filter_not R (fun l' => l' ∈ Finset.Icc (l - 2) (l + 2))]
              have h0 : ∑ l' ∈ R.filter (fun l' => l' ∉ Finset.Icc (l - 2) (l + 2)), c l l' = 0 := by
                refine Finset.sum_eq_zero fun l' hl' => ?_
                have := (Finset.mem_filter.mp hl').2
                simp only [Finset.mem_Icc, not_and_or, not_le] at this
                simp only [c]; rw [if_pos (by omega)]
              rw [h0, add_zero]
              refine (Finset.sum_le_sum fun l' _ => (show c l l' ≤ 1 by
                simp only [c]; split_ifs <;> norm_num)).trans ?_
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun l' hl' => (Finset.mem_filter.mp hl').2)
                (fun _ _ _ => zero_le_one)
          _ ≤ 5 := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
              have : l + 2 + 1 - (l - 2) ≤ 5 := by omega
              exact_mod_cast this
    _ = 5 * ∑ l ∈ R, A l := by rw [Finset.mul_sum]

end IndC

namespace IndC
open ComplexConjugate

lemma sq_sum_eq {R : Type*} [CommRing R] (P : ℕ → R) (m : ℕ) :
    (∑ l ∈ Finset.range m, P l) ^ 2 =
      ∑ l ∈ Finset.range m, P l * (P l + 2 * ∑ l' ∈ Finset.range l, P l') := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; ring

variable {q : ℕ} [NeZero q]

/-- the frequency product: `(Σ α_n Ψ(bn)) (Σ β_m Ψ(bm)) = Σ α_n β_m Ψ(b(n+m))` over the pairs
with nonzero coefficients -/
lemma prod_expand (I : Finset ℕ) (α β : ℕ → ℂ) (b : ZMod q) :
    (∑ n ∈ I, α n * ZMod.stdAddChar (b * (n : ZMod q))) *
      (∑ m ∈ I, β m * ZMod.stdAddChar (b * (m : ZMod q))) =
      ∑ nm ∈ (I ×ˢ I).filter (fun nm => α nm.1 ≠ 0 ∧ β nm.2 ≠ 0),
        α nm.1 * β nm.2 * ZMod.stdAddChar (b * ((nm.1 + nm.2 : ℕ) : ZMod q)) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun nm _ => ?_
  split_ifs with h
  · push_cast
    rw [mul_add, AddChar.map_add_eq_mul]; ring
  · rcases not_and_or.mp h with h | h <;> push_neg at h <;> simp [h]

end IndC

namespace IndC
open ComplexConjugate

variable {q : ℕ} [NeZero q]

/-- **the fourth moment of a sum of dyadic pieces** -/
lemma fourth_pieces (I : Finset ℕ) (x : ℕ → ℂ) (L : ℕ) (φ : ℕ → ℕ → ℝ) (Y B : ℝ) (hY : 0 < Y)
    (hB : 0 ≤ B)
    (hsupp : ∀ l n, φ l n ≠ 0 → (2 : ℝ) ^ l * Y / 2 < n ∧ (n : ℝ) < 2 ^ (l + 1) * Y)
    (hφ1 : ∀ l n, |φ l n| ≤ 1) (hφ2 : ∀ l n, |∑ l' ∈ Finset.range l, φ l' n| ≤ 1)
    (hblock : ∀ l ≤ L, ∀ b : ZMod q,
      ‖∑ n ∈ I, x n * φ l n * ZMod.stdAddChar (b * (n : ZMod q))‖ ≤ B)
    (hq : (2 : ℝ) ^ (L + 2) * Y < q) (hI : ∀ n ∈ I, n < q) :
    ∑ b : ZMod q, ‖∑ n ∈ I, x n * (∑ l ∈ Finset.range (L + 1), φ l n) *
        ZMod.stdAddChar (b * (n : ZMod q))‖ ^ 4 ≤
      45 * B ^ 2 * (L + 1) * (q * ∑ n ∈ I, ‖x n‖ ^ 2) := by
  set Ψ := fun (b : ZMod q) (n : ℕ) => ZMod.stdAddChar (b * (n : ZMod q))
  set ψ : ℕ → ℕ → ℝ := fun l n => φ l n + 2 * ∑ l' ∈ Finset.range l, φ l' n
  set P : ℕ → ZMod q → ℂ := fun l b => ∑ n ∈ I, x n * φ l n * Ψ b n
  set Q : ℕ → ZMod q → ℂ := fun l b => ∑ n ∈ I, x n * ψ l n * Ψ b n
  have hG : ∀ b, ∑ n ∈ I, x n * (∑ l ∈ Finset.range (L + 1), φ l n) * Ψ b n =
      ∑ l ∈ Finset.range (L + 1), P l b := by
    intro b; simp only [P]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; rw [Finset.mul_sum, Finset.sum_mul]
  have hQ : ∀ l b, Q l b = P l b + 2 * ∑ l' ∈ Finset.range l, P l' b := by
    intro l b
    have e : ∀ n, x n * (ψ l n : ℂ) * Ψ b n =
        x n * φ l n * Ψ b n + 2 * ∑ l' ∈ Finset.range l, x n * φ l' n * Ψ b n := by
      intro n
      simp only [ψ]; push_cast
      rw [mul_add, add_mul]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Q, P]
    rw [Finset.sum_congr rfl fun n _ => e n, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_comm]
  set K : ℕ → ZMod q → ℂ := fun l b => P l b * Q l b
  have h4 : ∀ b, ‖∑ n ∈ I, x n * (∑ l ∈ Finset.range (L + 1), φ l n) * Ψ b n‖ ^ 4 =
      ‖∑ l ∈ Finset.range (L + 1), K l b‖ ^ 2 := by
    intro b
    have hGK : (∑ l ∈ Finset.range (L + 1), P l b) ^ 2 = ∑ l ∈ Finset.range (L + 1), K l b := by
      rw [sq_sum_eq]
      exact Finset.sum_congr rfl fun l _ => by rw [show K l b = P l b * Q l b from rfl, hQ]
    rw [hG, ← hGK, norm_pow]; ring
  rw [Finset.sum_congr rfl fun b _ => h4 b]
  set S2 := ∑ n ∈ I, ‖x n‖ ^ 2
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => by positivity
  have hψ : ∀ l n, |ψ l n| ≤ 3 := fun l n => by
    simp only [ψ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; linarith [hφ1 l n, hφ2 l n]
  have hK : ∀ l ∈ Finset.range (L + 1), ∑ b : ZMod q, ‖K l b‖ ^ 2 ≤ B ^ 2 * (9 * (q * S2)) := by
    intro l hlR
    by_cases hl : l ≤ L
    · have hpars : ∑ b : ZMod q, ‖Q l b‖ ^ 2 = q * ∑ n ∈ I, ‖x n * ψ l n‖ ^ 2 :=
        parseval I (fun n => x n * ψ l n) (fun n => (n : ZMod q)) (by
          intro n hn m hm h
          have := (ZMod.natCast_eq_natCast_iff' n m q).mp h
          rwa [Nat.mod_eq_of_lt (hI n hn), Nat.mod_eq_of_lt (hI m hm)] at this)
      have hQb : ∑ b : ZMod q, ‖Q l b‖ ^ 2 ≤ 9 * (q * S2) := by
        rw [hpars]
        have : ∑ n ∈ I, ‖x n * ψ l n‖ ^ 2 ≤ 9 * S2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          have := hψ l n
          have h9 : |ψ l n| ^ 2 ≤ 9 := by nlinarith [abs_nonneg (ψ l n)]
          nlinarith [sq_nonneg ‖x n‖]
        have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
        nlinarith
      calc ∑ b : ZMod q, ‖K l b‖ ^ 2 ≤ ∑ b : ZMod q, B ^ 2 * ‖Q l b‖ ^ 2 := by
            refine Finset.sum_le_sum fun b _ => ?_
            simp only [K]
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hblock l hl b) 2)
              (by positivity)
        _ = B ^ 2 * ∑ b : ZMod q, ‖Q l b‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ B ^ 2 * (9 * (q * S2)) := mul_le_mul_of_nonneg_left hQb (by positivity)
    · exact absurd (Finset.mem_range.mp hlR) (by omega)
  have hψsupp : ∀ l m, ψ l m ≠ 0 → (m : ℝ) < 2 ^ (l + 1) * Y := by
    intro l m h
    by_contra hcon
    push_neg at hcon
    apply h
    have h0 : ∀ l'' ≤ l, φ l'' m = 0 := by
      intro l'' hl''
      by_contra hne
      have := (hsupp l'' m hne).2
      have : (2 : ℝ) ^ (l'' + 1) * Y ≤ 2 ^ (l + 1) * Y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hY.le
      linarith
    simp only [ψ, h0 l le_rfl, zero_add]
    rw [Finset.sum_eq_zero fun l' hl' => h0 l' (by have := Finset.mem_range.mp hl'; omega),
      mul_zero]
  have hfreq : ∀ l n m, φ l n ≠ 0 → ψ l m ≠ 0 →
      (2 : ℝ) ^ l * Y / 2 < ((n + m : ℕ) : ℝ) ∧ ((n + m : ℕ) : ℝ) < 2 ^ (l + 2) * Y := by
    intro l n m hn hm
    have h1 := hsupp l n hn
    have h2 := hψsupp l m hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    push_cast
    constructor
    · linarith [h1.1]
    · have : (2 : ℝ) ^ (l + 2) * Y = 2 ^ (l + 1) * Y + 2 ^ (l + 1) * Y := by ring
      linarith [h1.2]
  set α : ℕ → ℕ → ℂ := fun l n => x n * (φ l n : ℂ)
  set β : ℕ → ℕ → ℂ := fun l n => x n * (ψ l n : ℂ)
  set T : ℕ → Finset (ℕ × ℕ) := fun l => (I ×ˢ I).filter (fun nm => α l nm.1 ≠ 0 ∧ β l nm.2 ≠ 0)
  set γ : ℕ → ℕ × ℕ → ℂ := fun l nm => α l nm.1 * β l nm.2
  set fr : ℕ × ℕ → ZMod q := fun nm => ((nm.1 + nm.2 : ℕ) : ZMod q)
  have eK : ∀ l b, K l b = ∑ nm ∈ T l, γ l nm * ZMod.stdAddChar (b * fr nm) := by
    intro l b
    exact prod_expand I (α l) (β l) b
  have hortho : ∀ l ∈ Finset.range (L + 1), ∀ l' ∈ Finset.range (L + 1), l + 3 ≤ l' →
      ∑ b : ZMod q, K l b * conj (K l' b) = 0 := by
    intro l hl l' hl' hll
    rw [Finset.sum_congr rfl fun b _ => by rw [eK l b, eK l' b]]
    refine ortho (T l) (T l') (γ l) (γ l') fr fr ?_
    intro i hi k hk heq
    obtain ⟨-, hi1, hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨-, hk1, hk2⟩ := Finset.mem_filter.mp hk
    have fi := hfreq l i.1 i.2 (fun h => hi1 (by simp only [α, h, Complex.ofReal_zero, mul_zero]))
      (fun h => hi2 (by simp only [β, h, Complex.ofReal_zero, mul_zero]))
    have fk := hfreq l' k.1 k.2 (fun h => hk1 (by simp only [α, h, Complex.ofReal_zero, mul_zero]))
      (fun h => hk2 (by simp only [β, h, Complex.ofReal_zero, mul_zero]))
    have hL' : l' ≤ L := by have := Finset.mem_range.mp hl'; omega
    have hlt : ((i.1 + i.2 : ℕ) : ℝ) < ((k.1 + k.2 : ℕ) : ℝ) := by
      have : (2 : ℝ) ^ (l + 2) * Y ≤ 2 ^ l' * Y / 2 := by
        rw [le_div_iff₀ (by norm_num), mul_assoc, mul_comm Y 2, ← mul_assoc, ← pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hY.le
      linarith [fi.2, fk.1]
    have hkq : ((k.1 + k.2 : ℕ) : ℝ) < q := by
      have : (2 : ℝ) ^ (l' + 2) * Y ≤ 2 ^ (L + 2) * Y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hY.le
      linarith [fk.2]
    have hlt' : i.1 + i.2 < k.1 + k.2 := by exact_mod_cast hlt
    have hkq' : k.1 + k.2 < q := by exact_mod_cast hkq
    have := (ZMod.natCast_eq_natCast_iff' _ _ q).mp heq
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hkq'] at this
    omega
  have := almost_ortho L K (fun _ => B ^ 2 * (9 * (q * S2))) hK hortho
  refine this.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring


end IndC

namespace IndD
open IndA IndB IndC

/-- the dyadic ladder `U_l = min(2^l Y, Z)` -/
noncomputable def Ul (Y Z : ℝ) (l : ℕ) : ℝ := min (2 ^ l * Y) Z

/-- the number of steps -/
noncomputable def Lz (Y Z : ℝ) : ℕ := Nat.log 2 ⌊Z / Y⌋₊

lemma ladder (Y Z : ℝ) (hY : 0 < Y) (hYZ : Y ≤ Z) :
    2 ^ Lz Y Z * Y ≤ Z ∧ Z < 2 ^ (Lz Y Z + 1) * Y := by
  have h1 : 1 ≤ Z / Y := by rw [le_div_iff₀ hY]; linarith
  have hfl : 1 ≤ ⌊Z / Y⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  constructor
  · have := Nat.pow_log_le_self 2 (show ⌊Z / Y⌋₊ ≠ 0 by omega)
    have h2 : ((2 ^ Lz Y Z : ℕ) : ℝ) ≤ Z / Y :=
      le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith))
    push_cast at h2
    rwa [le_div_iff₀ hY] at h2
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊Z / Y⌋₊
    have h2 : Z / Y < ((2 ^ (Lz Y Z + 1) : ℕ) : ℝ) := by
      calc Z / Y < ⌊Z / Y⌋₊ + 1 := Nat.lt_floor_add_one _
        _ ≤ _ := by exact_mod_cast this
    push_cast at h2
    rwa [div_lt_iff₀ hY] at h2

lemma Ul_low (Y Z : ℝ) (hY : 0 < Y) (hYZ : Y ≤ Z) (l : ℕ) (hl : l ≤ Lz Y Z) :
    Ul Y Z l = 2 ^ l * Y := by
  unfold Ul
  apply min_eq_left
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hY.le)
    (ladder Y Z hY hYZ).1

lemma Ul_high (Y Z : ℝ) (hY : 0 < Y) (hYZ : Y ≤ Z) (l : ℕ) (hl : Lz Y Z + 1 ≤ l) :
    Ul Y Z l = Z := by
  unfold Ul
  apply min_eq_right
  exact le_trans (ladder Y Z hY hYZ).2.le
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hY.le)

lemma Ul_pos (Y Z : ℝ) (hY : 0 < Y) (hYZ : Y ≤ Z) (l : ℕ) : 0 < Ul Y Z l :=
  lt_min (by positivity) (by linarith)

lemma Ul_mono (Y Z : ℝ) (hY : 0 < Y) (l : ℕ) : Ul Y Z l ≤ Ul Y Z (l + 1) := by
  unfold Ul
  exact min_le_min_right _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ l)) hY.le)

lemma Ul_zero (Y Z : ℝ) (hYZ : Y ≤ Z) : Ul Y Z 0 = Y := by
  unfold Ul; simp [hYZ]

end IndD

namespace IndD
open IndA IndB IndC

variable (w : ℝ → ℝ) (hw : IsCutoff w)
include hw

lemma phi_zero (Y Z : ℝ) (hY : 0 < Y) (hYZ : Y ≤ Z) (l n : ℕ)
    (h : (n : ℝ) ≤ Ul Y Z l / 2 ∨ Ul Y Z (l + 1) ≤ n) :
    w (n / Ul Y Z (l + 1)) - w (n / Ul Y Z l) = 0 := by
  have h0 := Ul_pos Y Z hY hYZ l
  have h1 := Ul_pos Y Z hY hYZ (l + 1)
  have hm := Ul_mono Y Z hY l
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rcases h with h | h
  · have a : (n : ℝ) / Ul Y Z l ≤ 1 / 2 := by rw [div_le_iff₀ h0]; linarith
    have b : (n : ℝ) / Ul Y Z (l + 1) ≤ 1 / 2 :=
      le_trans (div_le_div_of_nonneg_left hn h0 hm) a
    rw [hw.2.2.1 _ (by positivity) b, hw.2.2.1 _ (by positivity) a, sub_self]
  · have a : 1 ≤ (n : ℝ) / Ul Y Z (l + 1) := by rw [le_div_iff₀ h1]; linarith
    have b : 1 ≤ (n : ℝ) / Ul Y Z l := le_trans a (div_le_div_of_nonneg_left hn h0 hm)
    rw [hw.2.2.2 _ a, hw.2.2.2 _ b, sub_self]

lemma phi_supp (Y Z : ℝ) (hY : 0 < Y) (hYZ : Y ≤ Z) (l n : ℕ)
    (h : w (n / Ul Y Z (l + 1)) - w (n / Ul Y Z l) ≠ 0) :
    (2 : ℝ) ^ l * Y / 2 < n ∧ (n : ℝ) < 2 ^ (l + 1) * Y := by
  by_cases hl : l ≤ Lz Y Z
  · have e := Ul_low Y Z hY hYZ l hl
    constructor
    · by_contra hc; push_neg at hc
      exact h (phi_zero w hw Y Z hY hYZ l n (Or.inl (by rw [e]; exact hc)))
    · by_contra hc; push_neg at hc
      exact h (phi_zero w hw Y Z hY hYZ l n (Or.inr (le_trans (min_le_left _ _) hc)))
  · push_neg at hl
    exfalso; apply h
    rw [Ul_high Y Z hY hYZ l (by omega), Ul_high Y Z hY hYZ (l + 1) (by omega), sub_self]

lemma phi_abs (Y Z : ℝ) (hY : 0 < Y) (hYZ : Y ≤ Z) (l n : ℕ) :
    |w (n / Ul Y Z (l + 1)) - w (n / Ul Y Z l)| ≤ 1 := by
  have a := hw.2.1 (n / Ul Y Z (l + 1)) (div_nonneg (Nat.cast_nonneg _) (Ul_pos Y Z hY hYZ _).le)
  have b := hw.2.1 (n / Ul Y Z l) (div_nonneg (Nat.cast_nonneg _) (Ul_pos Y Z hY hYZ _).le)
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma phi_partial (Y Z : ℝ) (hY : 0 < Y) (hYZ : Y ≤ Z) (l n : ℕ) :
    ∑ l' ∈ Finset.range l, (w (n / Ul Y Z (l' + 1)) - w (n / Ul Y Z l')) =
      w (n / Ul Y Z l) - w (n / Y) := by
  rw [Finset.sum_range_sub (fun l' => w (n / Ul Y Z l')), Ul_zero Y Z hYZ]

end IndD

namespace IndD
open IndA IndB IndC

variable {M : ℕ} [NeZero M] (F : Newform M 2) (w : ℝ → ℝ) (hw : IsCutoff w)
include hw

lemma moment_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, 0 < p → ∀ (q : ℕ) [NeZero q] (Y Z : ℝ),
    8 ≤ Y → Y ≤ Z → 4 * Z < q →
      ∑ b : ZMod q, ‖∑ n ∈ idx p Z, coeffF F n / n * (((w (n / Z) - w (n / Y)) : ℝ) : ℂ) *
        ZMod.stdAddChar (b * (n : ZMod q))‖ ^ 4 ≤
        C * q * ((Nat.log 2 ⌊Z⌋₊ : ℝ) + 2) ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := block_bound_p F w hw
  obtain ⟨C₁, hC₁, hms⟩ := ms_bound F
  refine ⟨45 * B ^ 2 * C₁, by positivity, fun p hp q _ Y Z hY8 hYZ hZq => ?_⟩
  have hY : 0 < Y := by linarith
  set L := Lz Y Z
  set φ : ℕ → ℕ → ℝ := fun l n => w (n / Ul Y Z (l + 1)) - w (n / Ul Y Z l)
  set x : ℕ → ℂ := fun n => coeffF F n / n
  have htel : ∀ n : ℕ, w (n / Z) - w (n / Y) = ∑ l ∈ Finset.range (L + 1), φ l n := by
    intro n
    rw [Finset.sum_range_sub (fun l => w (n / Ul Y Z l)), Ul_zero Y Z hYZ,
      Ul_high Y Z hY hYZ (L + 1) le_rfl]
  have hsum : ∀ b : ZMod q, ∑ n ∈ idx p Z, coeffF F n / n * (((w (n / Z) - w (n / Y)) : ℝ) : ℂ) *
      ZMod.stdAddChar (b * (n : ZMod q)) = ∑ n ∈ idx p Z, x n *
        ((∑ l ∈ Finset.range (L + 1), φ l n : ℝ) : ℂ) * ZMod.stdAddChar (b * (n : ZMod q)) := by
    intro b; refine Finset.sum_congr rfl fun n _ => ?_; rw [htel]
  rw [Finset.sum_congr rfl fun b _ => by rw [hsum b]]
  have hZpos : 0 < Z := by linarith
  have hidx : ∀ n ∈ idx p Z, 1 ≤ n ∧ (n : ℝ) ≤ Z ∧ ¬ p ∣ n := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp h1
    exact ⟨h3, (Nat.cast_le.mpr h4).trans (Nat.floor_le hZpos.le), h2⟩
  have hblock : ∀ l ≤ L, ∀ b : ZMod q,
      ‖∑ n ∈ idx p Z, x n * (φ l n : ℂ) * ZMod.stdAddChar (b * (n : ZMod q))‖ ≤ B := by
    intro l hl b
    set V := Ul Y Z l
    have hV : V = 2 ^ l * Y := Ul_low Y Z hY hYZ l hl
    have hV8 : 8 ≤ V := by
      rw [hV]; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := l)]
    have hV0 : 0 < V := by linarith
    set c := Ul Y Z (l + 1) / V
    have hc1 : 1 ≤ c := by rw [le_div_iff₀ hV0, one_mul]; exact Ul_mono Y Z hY l
    have hc2 : c ≤ 2 := by
      rw [div_le_iff₀ hV0, hV]
      have : Ul Y Z (l + 1) ≤ 2 ^ (l + 1) * Y := min_le_left _ _
      rw [pow_succ] at this; linarith
    have hblk := hB V c ((ZMod.val b : ℝ) / q) hV8 hc1 hc2 p hp
    set J := (Finset.range (⌈2 * V⌉₊ + 1)).filter (fun n => ¬ p ∣ n)
    set g : ℕ → ℂ := fun n => x n * (φ l n : ℂ) * ZMod.stdAddChar (b * (n : ZMod q))
    have hg : ∀ n, g n = coeffF F n / n * (((w (n / V / c) - w (n / V)) : ℝ) : ℂ) *
        exp (2 * π * I * n * ((ZMod.val b : ℝ) / q)) := by
      intro n
      simp only [g, x, φ]
      rw [psi_nat]
      have : (n : ℝ) / V / c = n / Ul Y Z (l + 1) := by
        simp only [c]; rw [div_div, mul_div_cancel₀ _ hV0.ne']
      rw [this]
    have hzero : ∀ n : ℕ, ((n : ℝ) ≤ V / 2 ∨ Ul Y Z (l + 1) ≤ n) → g n = 0 := by
      intro n hn
      simp only [g, φ]
      rw [phi_zero w hw Y Z hY hYZ l n hn]; simp
    have hUZ : Ul Y Z (l + 1) ≤ Z := min_le_right _ _
    have hUV : Ul Y Z (l + 1) ≤ 2 * V := by
      have : Ul Y Z (l + 1) ≤ 2 ^ (l + 1) * Y := min_le_left _ _
      rw [hV]; rw [pow_succ] at this; linarith
    have e1 : ∑ n ∈ idx p Z, g n = ∑ n ∈ idx p Z ∩ J, g n := by
      refine (Finset.sum_subset Finset.inter_subset_left fun n hn hnJ => ?_).symm
      apply hzero; right
      have hnp := (hidx n hn).2.2
      have : n ∉ Finset.range (⌈2 * V⌉₊ + 1) := fun h =>
        hnJ (Finset.mem_inter.mpr ⟨hn, Finset.mem_filter.mpr ⟨h, hnp⟩⟩)
      rw [Finset.mem_range, not_lt] at this
      have h' : (⌈2 * V⌉₊ + 1 : ℝ) ≤ n := by exact_mod_cast this
      have := Nat.le_ceil (2 * V)
      linarith
    have e2 : ∑ n ∈ J, g n = ∑ n ∈ idx p Z ∩ J, g n := by
      refine (Finset.sum_subset Finset.inter_subset_right fun n hn hnI => ?_).symm
      apply hzero
      obtain ⟨-, hnp⟩ := Finset.mem_filter.mp hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · left; simp; linarith
      · right
        have : ¬ n ≤ ⌊Z⌋₊ := fun h => hnI (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hn0, h⟩, hnp⟩, hn⟩)
        push_neg at this
        have h' := Nat.lt_floor_add_one Z
        have h'' : ((⌊Z⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at h''
        linarith
    show ‖∑ n ∈ idx p Z, g n‖ ≤ B
    rw [e1, ← e2, Finset.sum_congr rfl fun n _ => hg n]
    have e : ((((ZMod.val b : ℕ) : ℝ) / q : ℝ) : ℂ) = (((ZMod.val b : ℕ) : ℝ) : ℂ) / (q : ℂ) := by
      push_cast; ring
    rw [e] at hblk
    exact hblk
  have hq : (2 : ℝ) ^ (L + 2) * Y < q := by
    have := (ladder Y Z hY hYZ).1
    calc (2 : ℝ) ^ (L + 2) * Y = 4 * (2 ^ L * Y) := by ring
      _ ≤ 4 * Z := by linarith
      _ < q := hZq
  have hI : ∀ n ∈ idx p Z, n < q := by
    intro n hn
    have h := (hidx n hn).2.1
    have : (n : ℝ) < q := by linarith
    exact_mod_cast this
  have key := fourth_pieces (idx p Z) x L φ Y B hY hB0
    (fun l n hn => phi_supp w hw Y Z hY hYZ l n hn)
    (fun l n => phi_abs w hw Y Z hY hYZ l n)
    (fun l n => by
      rw [phi_partial w hw Y Z hY hYZ l n]
      have a := hw.2.1 (n / Ul Y Z l) (div_nonneg (Nat.cast_nonneg _) (Ul_pos Y Z hY hYZ _).le)
      have b := hw.2.1 (n / Y) (div_nonneg (Nat.cast_nonneg _) hY.le)
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2])
    hblock hq hI
  refine key.trans ?_
  -- the mean square and the number of pieces
  set K := Nat.log 2 ⌊Z⌋₊ + 1
  have hsub : idx p Z ⊆ Finset.range (2 ^ K) := by
    intro n hn
    have h1 : n ≤ ⌊Z⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊Z⌋₊
    exact Finset.mem_range.mpr (lt_of_le_of_lt h1 h2)
  have hS : ∑ n ∈ idx p Z, ‖x n‖ ^ 2 ≤ C₁ * ((Nat.log 2 ⌊Z⌋₊ : ℝ) + 2) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    have := hms K
    simp only [K] at this; push_cast at this
    linarith
  have hL : (L : ℝ) + 1 ≤ (Nat.log 2 ⌊Z⌋₊ : ℝ) + 2 := by
    have : L ≤ Nat.log 2 ⌊Z⌋₊ := by
      apply Nat.log_mono_right
      apply Nat.floor_le_floor
      rw [div_le_iff₀ hY]; nlinarith
    have : (L : ℝ) ≤ Nat.log 2 ⌊Z⌋₊ := by exact_mod_cast this
    linarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hS0 : 0 ≤ ∑ n ∈ idx p Z, ‖x n‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  calc 45 * B ^ 2 * (L + 1) * (q * ∑ n ∈ idx p Z, ‖x n‖ ^ 2)
      ≤ 45 * B ^ 2 * ((Nat.log 2 ⌊Z⌋₊ : ℝ) + 2) * (q * (C₁ * ((Nat.log 2 ⌊Z⌋₊ : ℝ) + 2))) := by
        gcongr
    _ = 45 * B ^ 2 * C₁ * q * ((Nat.log 2 ⌊Z⌋₊ : ℝ) + 2) ^ 2 := by ring

end IndD

open IndD AsymAux in
/-- §5, (individual): for each `η ∈ Δ`, the summand `F_η` of `T_Z - T_Y` with frequency
multiplier `η` satisfies `q⁻¹ ∑_a |F_η(a)|⁴ ≪ (log Z)²`. -/
theorem individual (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (s β c₁ c₂ : ℝ) (hs : 1 / 3 < s ∧ s < 1)
    (hβ : 0 < β ∧ β < s) (hc : 0 < c₁ ∧ c₁ ≤ c₂) (w : ℝ → ℝ) (hw : IsCutoff w) :
    ∃ C : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → ∀ η ∈ Delta p j,
        (∑ a : ZMod (p ^ j), ‖∑ n ∈ idx p (Zpar p β),
            lam F n / Real.sqrt n * (w (n / Zpar p β) - w (n / Ypar p β)) *
              ZMod.stdAddChar (a * (η : ZMod (p ^ j)) * (n : ZMod (p ^ j)))‖ ^ 4) / (p ^ j : ℝ) ≤
          C * Real.log (Zpar p β) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := moment_bound F w hw
  have hev := (ev_rpow_ge (β / 2) 3 (by linarith [hβ.1])).and
    (ev_rpow_ge (s - β) (4 / c₁) (by linarith [hβ.2]))
  obtain ⟨N, hN⟩ := ev_nat hev
  refine ⟨16 * C, max N 2, fun p hpf hP j hj hsc η hη => ?_⟩
  have hpp := hpf.out
  obtain ⟨h3, h4⟩ := hN p (le_trans (le_max_left _ _) hP)
  have hx0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  set Z := Zpar p β
  set Y := Ypar p β
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  have hxβ : (p : ℝ) ^ β = ((p : ℝ) ^ (β / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; ring_nf
  have hxβ9 : 9 ≤ (p : ℝ) ^ β := by rw [hxβ]; nlinarith
  have hY8 : 8 ≤ Y := by
    simp only [Y, Ypar]
    have : Real.exp 3 ≤ Real.exp ((p : ℝ) ^ (β / 2)) := Real.exp_le_exp.mpr h3
    have h' : (8 : ℝ) ≤ Real.exp 3 := by
      have h1 := Real.exp_one_gt_d9
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
      rw [this]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 3
    linarith
  have hYZ : Y ≤ Z := Up4A.Ypar_le_Zpar p β hβ.1
  have hZq : 4 * Z < ((p ^ j : ℕ) : ℝ) := by
    have hlogq : c₁ * (p : ℝ) ^ s ≤ Real.log ((p : ℝ) ^ j) := hsc.1
    have hxs : (p : ℝ) ^ β * (p : ℝ) ^ (s - β) = (p : ℝ) ^ s := by
      rw [← Real.rpow_add hx0]; ring_nf
    have h5 : 4 * (p : ℝ) ^ β ≤ c₁ * (p : ℝ) ^ s := by
      rw [← hxs]
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ c₁ * (p : ℝ) ^ β from
        mul_nonneg hc.1.le (by positivity))
      have hc0 : c₁ ≠ 0 := hc.1.ne'
      have e : c₁ * (p : ℝ) ^ β * (4 / c₁) = 4 * (p : ℝ) ^ β := by field_simp
      nlinarith
    have h6 : Real.log (4 * Z) < Real.log ((p : ℝ) ^ j) := by
      simp only [Z, Zpar]
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have : Real.log 4 < 2 := by
        have := Real.log_two_lt_d9
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
      linarith
    have := (Real.log_lt_log_iff (by simp only [Z, Zpar]; positivity) (by positivity)).mp h6
    push_cast; exact this
  have hmain := hC p hpp.pos (p ^ j) Y Z hY8 hYZ hZq
  -- reindex by `a ↦ aη` and rewrite the coefficients
  have hre : ∑ a : ZMod (p ^ j), ‖∑ n ∈ idx p Z, lam F n / Real.sqrt n * (w (n / Z) - w (n / Y)) *
      ZMod.stdAddChar (a * (η : ZMod (p ^ j)) * (n : ZMod (p ^ j)))‖ ^ 4 =
      ∑ b : ZMod (p ^ j), ‖∑ n ∈ idx p Z, coeffF F n / n * (((w (n / Z) - w (n / Y)) : ℝ) : ℂ) *
        ZMod.stdAddChar (b * (n : ZMod (p ^ j)))‖ ^ 4 := by
    rw [← Equiv.sum_comp (Units.mulRight η) (fun b : ZMod (p ^ j) => ‖∑ n ∈ idx p Z, coeffF F n / n *
      (((w (n / Z) - w (n / Y)) : ℝ) : ℂ) * ZMod.stdAddChar (b * (n : ZMod (p ^ j)))‖ ^ 4)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hin : ∀ n ∈ idx p Z, lam F n / Real.sqrt n * (w (n / Z) - w (n / Y)) *
        ZMod.stdAddChar (a * (η : ZMod (p ^ j)) * (n : ZMod (p ^ j))) =
        coeffF F n / n * (((w (n / Z) - w (n / Y)) : ℝ) : ℂ) *
          ZMod.stdAddChar ((Units.mulRight η) a * (n : ZMod (p ^ j))) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hs : ((Real.sqrt n : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
      rw [show (Units.mulRight η) a = a * (η : ZMod (p ^ j)) from rfl]
      simp only [lam]
      rw [div_div, hs]
      push_cast
      ring
    rw [Finset.sum_congr rfl hin]
  rw [hre]
  have hq0 : (0 : ℝ) < (p ^ j : ℝ) := by positivity
  rw [div_le_iff₀ hq0]
  refine hmain.trans ?_
  have hLz : (Nat.log 2 ⌊Z⌋₊ : ℝ) ≤ 2 * (p : ℝ) ^ β := Up4D.Lz_le p β
  have hlogZ : Real.log Z = (p : ℝ) ^ β := log_Zpar p β
  rw [hlogZ]
  have : ((Nat.log 2 ⌊Z⌋₊ : ℝ) + 2) ^ 2 ≤ 16 * ((p : ℝ) ^ β) ^ 2 := by
    have h0 : (0 : ℝ) ≤ Nat.log 2 ⌊Z⌋₊ := Nat.cast_nonneg _
    nlinarith
  have := mul_le_mul_of_nonneg_left this (mul_nonneg hC0 hq0.le)
  push_cast
  nlinarith [this]

end IndSec

/-! ## (mix): the mixed moment (M) -/

section MixGSec
open scoped ComplexConjugate

namespace MixG

/-- `exp(a) * exp(b) = exp(a + b)`, stated for bounds -/
lemma e3 (L : ℝ) : Real.exp (L / 200) * Real.exp (L / 200) * Real.exp (L / 200) =
    Real.exp (3 * L / 200) := by
  rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- term t1 -/
lemma t1 (L U Cl Ct : ℝ) (hL : 1 ≤ L) (hU : 2 ≤ U)
    (hUE : U ≤ Real.exp (L / 200)) (hlU : 1 + Real.log U ≤ Real.exp (L / 200))
    (hA : Real.pi * Cl * (1 + Ct) ≤ Real.exp (L / 200)) :
    Real.pi * U / Real.exp (3 / 2 * L) * (Cl * (1 + Real.log U) * (1 + Ct)) ≤ 1 := by
  have hlog : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have e : Real.pi * U / Real.exp (3 / 2 * L) * (Cl * (1 + Real.log U) * (1 + Ct)) =
      (Real.pi * Cl * (1 + Ct)) * U * (1 + Real.log U) / Real.exp (3 / 2 * L) := by ring
  rw [e, div_le_one (Real.exp_pos _)]
  calc (Real.pi * Cl * (1 + Ct)) * U * (1 + Real.log U)
      ≤ Real.exp (L / 200) * Real.exp (L / 200) * Real.exp (L / 200) := by
        gcongr
    _ = Real.exp (3 * L / 200) := e3 L
    _ ≤ Real.exp (3 / 2 * L) := Real.exp_le_exp.mpr (by linarith)

/-- term t3 (`Y₀ = (p^{j-1})^{1/8}`) -/
lemma t3 (L U P x Sc K₁ : ℝ) (hL : 1 ≤ L) (hx : 1 ≤ x) (hU0 : 0 ≤ U) (hSc : 0 ≤ Sc) (hK₁ : 0 ≤ K₁)
    (hSc' : Sc ≤ K₁ * U) (hUE : U ≤ Real.exp (L / 200)) (hxE : x ≤ Real.exp (L / 200))
    (hP : Real.exp L ≤ P * x) (hA : K₁ * K₁ ≤ Real.exp (L / 200)) :
    Sc * ((x - 1) * K₁ * (P ^ (1 / 8 : ℝ)) ^ (-(3 / 8 : ℝ))) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hP0 : 0 < P := by
    by_contra h; push Not at h
    have : P * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hx0.le
    linarith [Real.exp_pos L]
  have hPl : Real.exp (L * (1 - 1 / 200)) ≤ P := by
    rw [mul_sub, mul_one, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    calc Real.exp L ≤ P * x := hP
      _ ≤ P * Real.exp (L * (1 / 200)) := by
          gcongr; rw [show L * (1 / 200) = L / 200 by ring]; exact hxE
  have hpw : (P ^ (1 / 8 : ℝ)) ^ (-(3 / 8 : ℝ)) ≤ Real.exp (L * (1 - 1 / 200)) ^ (-(3 / 64 : ℝ)) := by
    rw [← Real.rpow_mul hP0.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hPl (by norm_num) |>.trans (le_of_eq (by norm_num))
  rw [← Real.exp_mul] at hpw
  have hpw0 : 0 ≤ (P ^ (1 / 8 : ℝ)) ^ (-(3 / 8 : ℝ)) := by positivity
  calc Sc * ((x - 1) * K₁ * (P ^ (1 / 8 : ℝ)) ^ (-(3 / 8 : ℝ)))
      ≤ (K₁ * U) * (x * K₁ * Real.exp (L * (1 - 1 / 200) * -(3 / 64))) := by
        gcongr
        · linarith
    _ = (K₁ * K₁) * U * x * Real.exp (L * (1 - 1 / 200) * -(3 / 64)) := by ring
    _ ≤ Real.exp (L / 200) * Real.exp (L / 200) * Real.exp (L / 200) *
          Real.exp (L * (1 - 1 / 200) * -(3 / 64)) := by gcongr
    _ = Real.exp (3 * L / 200 + L * (1 - 1 / 200) * -(3 / 64)) := by rw [e3, Real.exp_add]
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)


/-- term t4 -/
lemma t4 (L U P x Sc K₁ T₀ N : ℝ) (hL : 1 ≤ L) (hx : 1 ≤ x) (hU0 : 0 ≤ U) (hSc : 0 ≤ Sc)
    (hK₁ : 0 ≤ K₁) (hSc' : Sc ≤ K₁ * U) (hUE : U ≤ Real.exp (L / 200))
    (hxE : x ≤ Real.exp (L / 200)) (hLE : L ≤ Real.exp (L / 200))
    (hP : Real.exp L ≤ P * x) (hP0 : 0 < P) (hN0 : 0 ≤ N) (hN : N ≤ T₀ / P)
    (hT : T₀ ≤ 2 * Real.exp (3 / 2 * L) * L) (hA : 4 * K₁ * K₁ ≤ Real.exp (L / 200)) :
    Sc * ((x - 1) * K₁ * (P ^ (-(3 / 8 : ℝ)) * N ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8))) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 ≤ T₀ := by
    have := div_nonneg_iff.mp (hN0.trans hN)
    rcases this with h | h
    · exact h.1
    · linarith [h.2]
  have hPl : Real.exp (L * (1 - 1 / 200)) ≤ P := by
    rw [mul_sub, mul_one, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    calc Real.exp L ≤ P * x := hP
      _ ≤ P * Real.exp (L * (1 / 200)) := by
          gcongr; rw [show L * (1 / 200) = L / 200 by ring]; exact hxE
  -- the rpow factor
  have hR : P ^ (-(3 / 8 : ℝ)) * N ^ (1 - 3 / 8 : ℝ) ≤
      2 * Real.exp (15 / 16 * L) * L / Real.exp (L * (1 - 1 / 200)) := by
    have h1 : N ^ (1 - 3 / 8 : ℝ) ≤ (T₀ / P) ^ (1 - 3 / 8 : ℝ) :=
      Real.rpow_le_rpow hN0 hN (by norm_num)
    have h2 : P ^ (-(3 / 8 : ℝ)) * (T₀ / P) ^ (1 - 3 / 8 : ℝ) = T₀ ^ (5 / 8 : ℝ) / P := by
      rw [Real.div_rpow hT0 hP0.le, show (1 - 3 / 8 : ℝ) = 5 / 8 by norm_num]
      calc P ^ (-(3 / 8 : ℝ)) * (T₀ ^ (5 / 8 : ℝ) / P ^ (5 / 8 : ℝ))
          = T₀ ^ (5 / 8 : ℝ) * (P ^ (-(3 / 8 : ℝ)) / P ^ (5 / 8 : ℝ)) := by ring
        _ = T₀ ^ (5 / 8 : ℝ) * P ^ (-1 : ℝ) := by rw [← Real.rpow_sub hP0]; norm_num
        _ = T₀ ^ (5 / 8 : ℝ) / P := by rw [Real.rpow_neg_one]; ring
    have h3 : T₀ ^ (5 / 8 : ℝ) ≤ 2 * Real.exp (15 / 16 * L) * L := by
      calc T₀ ^ (5 / 8 : ℝ) ≤ (2 * Real.exp (3 / 2 * L) * L) ^ (5 / 8 : ℝ) :=
            Real.rpow_le_rpow hT0 hT (by norm_num)
        _ = 2 ^ (5 / 8 : ℝ) * Real.exp (15 / 16 * L) * L ^ (5 / 8 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by norm_num)
              (Real.exp_pos _).le, ← Real.exp_mul]
            ring_nf
        _ ≤ 2 * Real.exp (15 / 16 * L) * L := by
            gcongr
            · calc (2 : ℝ) ^ (5 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
            · calc L ^ (5 / 8 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
                _ = L := Real.rpow_one L
    calc P ^ (-(3 / 8 : ℝ)) * N ^ (1 - 3 / 8 : ℝ) ≤ P ^ (-(3 / 8 : ℝ)) * (T₀ / P) ^ (1 - 3 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = T₀ ^ (5 / 8 : ℝ) / P := h2
      _ ≤ _ := div_le_div₀ (by positivity) h3 (Real.exp_pos _) hPl
  have hR0 : 0 ≤ P ^ (-(3 / 8 : ℝ)) * N ^ (1 - 3 / 8 : ℝ) := by positivity
  calc Sc * ((x - 1) * K₁ * (P ^ (-(3 / 8 : ℝ)) * N ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8)))
      ≤ (K₁ * U) * (x * K₁ * ((2 * Real.exp (15 / 16 * L) * L /
          Real.exp (L * (1 - 1 / 200))) / (1 - 3 / 8))) := by
        gcongr
        linarith
    _ = (16 / 5 * K₁ * K₁) * U * x * L * (Real.exp (15 / 16 * L) / Real.exp (L * (1 - 1 / 200))) := by
        ring
    _ ≤ Real.exp (L / 200) * Real.exp (L / 200) * Real.exp (L / 200) * Real.exp (L / 200) *
          (Real.exp (15 / 16 * L) / Real.exp (L * (1 - 1 / 200))) := by
        have : 16 / 5 * K₁ * K₁ ≤ Real.exp (L / 200) := by nlinarith
        gcongr
    _ = Real.exp (4 * L / 200 + 15 / 16 * L - L * (1 - 1 / 200)) := by
        rw [show 4 * L / 200 + 15 / 16 * L - L * (1 - 1 / 200) =
          L / 200 + L / 200 + L / 200 + L / 200 + 15 / 16 * L - L * (1 - 1 / 200) by ring]
        rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)

/-- term t5 -/
lemma t5 (L U Sc K₁ T₀ : ℝ) (hL : 1 ≤ L) (hU0 : 0 ≤ U) (hSc : 0 ≤ Sc) (hK₁ : 0 ≤ K₁)
    (hSc' : Sc ≤ K₁ * U) (hUE : U ≤ Real.exp (L / 200))
    (hT : Real.exp (3 / 2 * L) * L ≤ T₀) (hA : 2 * K₁ * K₁ ≤ Real.exp (L / 200)) :
    Sc * (K₁ * Real.exp (-(2 * Real.pi / Real.exp (3 / 2 * L)) * T₀) *
      (1 + 1 / (2 * Real.pi / Real.exp (3 / 2 * L)))) ≤ 1 := by
  have hpi := Real.pi_gt_three
  set C := Real.exp (3 / 2 * L)
  have hC0 : 0 < C := Real.exp_pos _
  have hC1 : 1 ≤ C := Real.one_le_exp (by linarith)
  have h1 : Real.exp (-(2 * Real.pi / C) * T₀) ≤ Real.exp (-(2 * Real.pi) * L) := by
    rw [Real.exp_le_exp]
    have : C * L ≤ T₀ := hT
    have h2 : 2 * Real.pi / C * T₀ ≥ 2 * Real.pi * L := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hC0]; nlinarith
    linarith
  have h2 : 1 + 1 / (2 * Real.pi / C) ≤ 2 * C := by
    rw [one_div_div]
    have : C / (2 * Real.pi) ≤ C := div_le_self hC0.le (by linarith)
    linarith
  calc Sc * (K₁ * Real.exp (-(2 * Real.pi / C) * T₀) * (1 + 1 / (2 * Real.pi / C)))
      ≤ (K₁ * U) * (K₁ * Real.exp (-(2 * Real.pi) * L) * (2 * C)) := by
        gcongr
    _ = (2 * K₁ * K₁) * U * (C * Real.exp (-(2 * Real.pi) * L)) := by ring
    _ ≤ Real.exp (L / 200) * Real.exp (L / 200) * (C * Real.exp (-(2 * Real.pi) * L)) := by gcongr
    _ = Real.exp (2 * L / 200 + 3 / 2 * L - 2 * Real.pi * L) := by
        simp only [C]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)

/-- term tB (the dual term) -/
lemma tB (L U x D Sc K₁ X T₁ : ℝ) (hL : 1 ≤ L) (hx : 1 ≤ x) (hU0 : 0 ≤ U) (hSc : 0 ≤ Sc)
    (hK₁ : 0 ≤ K₁) (hSc' : Sc ≤ K₁ * U) (hUE : U ≤ Real.exp (L / 200))
    (hxE : x ≤ Real.exp (L / 200)) (hLE : L ≤ Real.exp (L / 200))
    (hD : Real.exp (L * (199 / 400)) ≤ D) (hX1 : 1 ≤ X) (hXE : X ≤ Real.exp (L * (101 / 200)))
    (hT1 : X * L ≤ T₁) (hT2 : T₁ ≤ 2 * X * L) (hA : 12 * K₁ * K₁ ≤ Real.exp (L / 200)) :
    2 * x / D * Sc * (K₁ * (T₁ ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8) +
      Real.exp (-(2 * Real.pi / X) * T₁) * (1 + 1 / (2 * Real.pi / X)))) ≤ 1 := by
  have hpi := Real.pi_gt_three
  have hX0 : 0 < X := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD
  have hT0 : 0 ≤ T₁ := le_trans (by positivity) hT1
  set E := Real.exp (L * (505 / 1600) + L / 200)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hb1 : T₁ ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8) ≤ 4 * E := by
    have h1 : T₁ ^ (1 - 3 / 8 : ℝ) ≤ (2 * X * L) ^ (5 / 8 : ℝ) := by
      norm_num; exact Real.rpow_le_rpow hT0 hT2 (by norm_num)
    have h2 : (2 * X * L) ^ (5 / 8 : ℝ) ≤ 2 * E := by
      rw [Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by norm_num) hX0.le]
      have a1 : (2 : ℝ) ^ (5 / 8 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (5 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have a2 : X ^ (5 / 8 : ℝ) ≤ Real.exp (L * (505 / 1600)) := by
        calc X ^ (5 / 8 : ℝ) ≤ Real.exp (L * (101 / 200)) ^ (5 / 8 : ℝ) :=
              Real.rpow_le_rpow hX0.le hXE (by norm_num)
          _ = Real.exp (L * (505 / 1600)) := by rw [← Real.exp_mul]; ring_nf
      have a3 : L ^ (5 / 8 : ℝ) ≤ Real.exp (L / 200) := by
        calc L ^ (5 / 8 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
          _ = L := Real.rpow_one L
          _ ≤ _ := hLE
      calc 2 ^ (5 / 8 : ℝ) * X ^ (5 / 8 : ℝ) * L ^ (5 / 8 : ℝ)
          ≤ 2 * Real.exp (L * (505 / 1600)) * Real.exp (L / 200) := by gcongr
        _ = 2 * E := by simp only [E]; rw [Real.exp_add]; ring
    calc T₁ ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8) = 8 / 5 * T₁ ^ (1 - 3 / 8 : ℝ) := by ring
      _ ≤ 8 / 5 * (2 * E) := by gcongr; exact h1.trans h2
      _ ≤ 4 * E := by linarith
  have hb2 : Real.exp (-(2 * Real.pi / X) * T₁) * (1 + 1 / (2 * Real.pi / X)) ≤ 2 * E := by
    have h1 : Real.exp (-(2 * Real.pi / X) * T₁) ≤ Real.exp (-(2 * Real.pi) * L) := by
      rw [Real.exp_le_exp]
      have h2 : 2 * Real.pi / X * T₁ ≥ 2 * Real.pi * L := by
        rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hX0]; nlinarith
      linarith
    have h2 : 1 + 1 / (2 * Real.pi / X) ≤ 2 * X := by
      rw [one_div_div]
      have : X / (2 * Real.pi) ≤ X := div_le_self hX0.le (by linarith)
      linarith
    calc Real.exp (-(2 * Real.pi / X) * T₁) * (1 + 1 / (2 * Real.pi / X))
        ≤ Real.exp (-(2 * Real.pi) * L) * (2 * Real.exp (L * (101 / 200))) := by
          gcongr; linarith
      _ = 2 * Real.exp (-(2 * Real.pi) * L + L * (101 / 200)) := by rw [Real.exp_add]; ring
      _ ≤ 2 * 1 := by gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ ≤ 2 * E := by linarith
  calc 2 * x / D * Sc * (K₁ * (T₁ ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8) +
        Real.exp (-(2 * Real.pi / X) * T₁) * (1 + 1 / (2 * Real.pi / X))))
      ≤ 2 * x / Real.exp (L * (199 / 400)) * (K₁ * U) * (K₁ * (4 * E + 2 * E)) := by
        gcongr
    _ = (12 * K₁ * K₁) * x * U * (E / Real.exp (L * (199 / 400))) := by ring
    _ ≤ Real.exp (L / 200) * Real.exp (L / 200) * Real.exp (L / 200) *
          (E / Real.exp (L * (199 / 400))) := by gcongr
    _ = Real.exp (3 * L / 200 + (L * (505 / 1600) + L / 200) - L * (199 / 400)) := by
        rw [Real.exp_sub, Real.exp_add, e3]; simp only [E]; ring
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)


/-- the scale facts, for large `p` -/
lemma ev_scale (s β c₁ A : ℝ) (hs : 0 < s) (hβ : β < s) (hc₁ : 0 < c₁) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → ∀ L : ℝ, c₁ * (p : ℝ) ^ s ≤ L →
      1 ≤ L ∧ (p : ℝ) ≤ Real.exp (L / 200) ∧ (p : ℝ) ^ β ≤ L / 200 ∧ L ≤ Real.exp (L / 200) ∧
        A ≤ Real.exp (L / 200) := by
  set L₀ := max 80000 (200 * Real.log (max A 1))
  have hc' : 0 < c₁ / 200 := by positivity
  obtain ⟨N, hN⟩ := AsymAux.ev_nat (((AsymAux.ev_rpow_ge s (L₀ / c₁) hs).and
    ((isLittleO_log_rpow_atTop hs).bound hc')).and
    (((tendsto_rpow_neg_atTop (show 0 < s - β by linarith)).eventually
      (ge_mem_nhds hc')).and (Filter.eventually_ge_atTop 1)))
  refine ⟨N, fun p hp L hL => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, hx1⟩ := hN p hp
  set x : ℝ := (p : ℝ)
  have hx0 : 0 < x := by linarith
  have hxs : 0 < x ^ s := by positivity
  have hL0 : L₀ ≤ L := by
    have := mul_le_mul_of_nonneg_left h1 hc₁.le
    rw [mul_div_cancel₀ _ hc₁.ne'] at this
    linarith
  have hL8 : 80000 ≤ L := le_trans (le_max_left _ _) hL0
  have hLA : 200 * Real.log (max A 1) ≤ L := le_trans (le_max_right _ _) hL0
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · have hlog : Real.log x ≤ c₁ / 200 * x ^ s := by
      have := h2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
        abs_of_pos hxs] at this
      exact this
    calc x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
      _ ≤ Real.exp (L / 200) := Real.exp_le_exp.mpr (by nlinarith)
  · have e : x ^ β = x ^ s * x ^ (-(s - β)) := by
      rw [← Real.rpow_add hx0]; ring_nf
    rw [e]
    have : x ^ s * x ^ (-(s - β)) ≤ x ^ s * (c₁ / 200) := mul_le_mul_of_nonneg_left h3 hxs.le
    nlinarith
  · have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L / 200 by linarith)
    nlinarith
  · calc A ≤ max A 1 := le_max_left _ _
      _ = Real.exp (Real.log (max A 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (L / 200) := Real.exp_le_exp.mpr (by linarith)


set_option maxHeartbeats 1000000 in
/-- **(M)**: the mixed moment minus the mean square is bounded -/
theorem mixed (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (hF : E.IsNewformOf F) (s β c₁ c₂ : ℝ) (hs : 1 / 3 < s ∧ s < 1) (hβ : 0 < β ∧ β < s)
    (hc : 0 < c₁ ∧ c₁ ≤ c₂) (w : ℝ → ℝ) (hw : IsCutoff w) :
    ∃ K : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → ∀ U : ℝ, 2 ≤ U → U ≤ Zpar p β →
        ‖(∑ χ ∈ Xchars p j, twistedL F χ * conj (PU F w p χ U)) / (Xchars p j).card -
          ((∑ χ ∈ Xchars p j, ‖PU F w p χ U‖ ^ 2) / (Xchars p j).card : ℝ)‖ ≤ K := by
  obtain ⟨wE, hwE, hafe⟩ := afe E F hF
  obtain ⟨Cl, hline⟩ := line_bound E F hF
  obtain ⟨Ct, Pt, htail⟩ := tail s c₁ c₂ (1 / 2) 1 hs hc ⟨by norm_num, by norm_num⟩
  obtain ⟨C₁, hC₁, hlam⟩ := Up4A.lam_bound F hF
  obtain ⟨Cd, hCd, hdiv⟩ := TauCeti.exists_pos_card_divisors_pow_le_rpow 2
    (show (0 : ℝ) < 1 / 8 by norm_num)
  set Cl' := max Cl 0
  set Ct' := 2 * max Ct 0
  have hCl' : 0 ≤ Cl' := le_max_right _ _
  have hCt' : 0 ≤ Ct' := by have := le_max_right Ct 0; positivity
  set K₁ := C₁ * Cd + 1
  have hK₁pos : 0 < K₁ := by positivity
  have hK₁ : ∀ l : ℕ, 1 ≤ l → ‖lam F l‖ / Real.sqrt l ≤ K₁ * (l : ℝ) ^ (-(3 / 8 : ℝ)) := by
    intro l hl
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    have h2 := hlam l hl
    have h3 := hdiv l (by omega)
    have hsq : Real.sqrt l = (l : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    calc ‖lam F l‖ / Real.sqrt l ≤ C₁ * (Cd * (l : ℝ) ^ (1 / 8 : ℝ)) / (l : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hsq]
          exact div_le_div_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 hC₁))
            (by positivity)
      _ = C₁ * Cd * (l : ℝ) ^ (-(3 / 8 : ℝ)) := by
          rw [mul_div_assoc, mul_div_assoc, ← Real.rpow_sub hl0]; norm_num; ring
      _ ≤ K₁ * (l : ℝ) ^ (-(3 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by simp only [K₁]; linarith) (by positivity)
  have hline' : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl' * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)) := by
    intro a b ha hb H H' hH hHH
    refine (hline a b ha hb H H' hH hHH).trans ?_
    have : 0 ≤ (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)) := by
      have : 0 ≤ Real.log (H' / H) :=
        Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
      positivity
    have e : ∀ c : ℝ, c * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 *
        (1 + Real.log (H' / H)) = c * ((a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 *
        (1 + Real.log (H' / H))) := fun c => by ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  set A := Real.pi * Cl' * (1 + Ct') + 12 * K₁ * K₁ + M
  obtain ⟨N, hN⟩ := ev_scale s β c₁ A (by linarith) hβ.2 hc.1
  refine ⟨2 * (4 * Cl' * (1 + Ct') + 4) + 1, max (max N Pt) (M + 3),
    fun p hpf hP j hj hsc U hU2 hUZ => ?_⟩
  have hpp := hpf.out
  have hpN : N ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
  have hpt : Pt ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  have hpM3 : M + 3 ≤ p := le_trans (le_max_right _ _) hP
  have hp2 : p ≠ 2 := by omega
  have hpM : ¬ p ∣ M := fun h => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) h; omega
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  set L := Real.log ((p : ℝ) ^ j)
  obtain ⟨hL1, hxE, hβE, hLE, hAE⟩ := hN p hpN L hsc.1
  have hx1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
  have hx3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hx0 : (0 : ℝ) < p := by linarith
  have hq : (p : ℝ) ^ j = Real.exp L := (Real.exp_log (by positivity)).symm
  have hA0 : 0 ≤ Real.pi * Cl' * (1 + Ct') := by have := Real.pi_pos; positivity
  have hK0 : 0 ≤ K₁ * K₁ := by positivity
  have hAa : Real.pi * Cl' * (1 + Ct') ≤ Real.exp (L / 200) := le_trans (by
    simp only [A]; have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; nlinarith) hAE
  have hAk : 12 * K₁ * K₁ ≤ Real.exp (L / 200) := le_trans (by
    simp only [A]; have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; nlinarith) hAE
  have hAM : (M : ℝ) ≤ Real.exp (L / 200) := le_trans (by
    simp only [A]; nlinarith) hAE
  -- `U`
  have hlogU : Real.log U ≤ (p : ℝ) ^ β := by
    have := Real.log_le_log (by linarith) hUZ; rwa [AsymAux.log_Zpar] at this
  have hUE : U ≤ Real.exp (L / 200) :=
    hUZ.trans (Real.exp_le_exp.mpr hβE)
  have hlU : 1 + Real.log U ≤ Real.exp (L / 200) := by
    have := Real.add_one_le_exp (L / 200); linarith
  have hU0 : 0 ≤ U := by linarith
  -- the moduli
  set P1 := (p : ℝ) ^ (j - 1)
  have hP1x : P1 * p = Real.exp L := by rw [← hq, ← pow_succ]; congr 1; omega
  have hP1l : Real.exp (L * (1 - 1 / 200)) ≤ P1 := by
    rw [mul_sub, mul_one, Real.exp_sub, div_le_iff₀ (Real.exp_pos _), ← hP1x]
    gcongr; rw [show L * (1 / 200) = L / 200 by ring]; exact hxE
  have hP11 : 1 ≤ P1 := one_le_pow₀ hx1
  set Y₀ := P1 ^ (1 / 8 : ℝ)
  have hUY : U ≤ Y₀ := by
    calc U ≤ Real.exp (L / 200) := hUE
      _ ≤ Real.exp (L * (1 - 1 / 200)) ^ (1 / 8 : ℝ) := by
          rw [← Real.exp_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ Y₀ := Real.rpow_le_rpow (Real.exp_pos _).le hP1l (by norm_num)
  have hY8 : Y₀ ^ 8 = P1 := by
    simp only [Y₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hYP : Y₀ ≤ P1 := by
    calc Y₀ ≤ P1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP11 (by norm_num)
      _ = P1 := Real.rpow_one _
  have hYY : Y₀ * Y₀ = P1 ^ (1 / 4 : ℝ) := by
    simp only [Y₀]; rw [← Real.rpow_add (by linarith)]; norm_num
  have hY0 : 0 ≤ Y₀ := by positivity
  set C := Real.exp (3 / 2 * L)
  have hC0 : 0 < C := Real.exp_pos _
  have hCL : 1 ≤ C * L := by
    have : 1 ≤ C := Real.one_le_exp (by linarith)
    nlinarith
  set T₀ := ⌈C * L⌉₊
  have hT0a : C * L ≤ (T₀ : ℝ) := Nat.le_ceil _
  have hT0b : (T₀ : ℝ) ≤ 2 * C * L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ C * L by linarith); linarith
  set Sc := ∑ n ∈ idx p U, ‖lam F n / Real.sqrt n * (w (n / U) : ℂ)‖
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hScU : Sc ≤ K₁ * U := by
    calc Sc ≤ ∑ _n ∈ idx p U, K₁ := Finset.sum_le_sum fun n hn => by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have hw1 : ‖(w (n / U) : ℂ)‖ ≤ 1 := by
            have := hw.2.1 (n / U) (by positivity)
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
          have h1 := hK₁ n hn1
          have h2 : (n : ℝ) ^ (-(3 / 8 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
          have h3 : ‖lam F n / Real.sqrt n‖ = ‖lam F n‖ / Real.sqrt n := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [norm_mul, h3]
          calc ‖lam F n‖ / Real.sqrt n * ‖(w (n / U) : ℂ)‖ ≤ ‖lam F n‖ / Real.sqrt n * 1 := by
                gcongr
            _ ≤ K₁ * 1 := by rw [mul_one, mul_one]; nlinarith
            _ = K₁ := mul_one _
      _ = (idx p U).card * K₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ U * K₁ := by
          refine mul_le_mul_of_nonneg_right ?_ hK₁pos.le
          have : (idx p U).card ≤ ⌊U⌋₊ := by
            unfold idx
            exact (Finset.card_filter_le _ _).trans (by simp)
          exact le_trans (by exact_mod_cast this) (Nat.floor_le hU0)
      _ = K₁ * U := mul_comm _ _
  -- the partial-sum bounds for `i ∈ {j, j-1}`
  set Bf : ℕ → ℝ := fun i => Real.pi * U / C * (Cl' * (1 + Real.log U) * (1 + Ct')) +
    2 * (2 * Cl' * (1 + Ct')) + Sc * (((p : ℝ) - 1) * K₁ * (Y₀ ^ (-(3 / 8 : ℝ)) +
      ((p ^ i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ)) * ((T₀ / p ^ i : ℕ) : ℝ) ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8)) +
      K₁ * Real.exp (-(2 * Real.pi / C) * T₀) * (1 + 1 / (2 * Real.pi / C)))
  have hBi : ∀ i : ℕ, j - 1 ≤ i → i ≤ j → (∀ Nn : ℕ,
      ∑ l ∈ (Finset.range Nn).filter (fun l => ¬ p ∣ l),
        ‖coeffF F l / l * (Real.exp (-(2 * Real.pi * l / C)) : ℂ) -
          (if l ∈ idx p U then lam F l / Real.sqrt l * (w (l / U) : ℂ) else 0)‖ *
        ∑ n ∈ idx p U, ‖lam F n / Real.sqrt n * (w (n / U) : ℂ)‖ * MixE.ind p i l n ≤ Bf i) ∧
      Bf i ≤ 4 * Cl' * (1 + Ct') + 4 := by
    intro i hi1 hi2
    have hPi : P1 ≤ (p : ℝ) ^ i := pow_le_pow_right₀ hx1 hi1
    have hPi' : ((p ^ i : ℕ) : ℝ) = (p : ℝ) ^ i := by push_cast; rfl
    have hPix : Real.exp L ≤ ((p ^ i : ℕ) : ℝ) * p := by
      rw [hPi', ← hP1x]; exact mul_le_mul_of_nonneg_right hPi hx0.le
    have hPi0 : (0 : ℝ) < ((p ^ i : ℕ) : ℝ) := by rw [hPi']; positivity
    constructor
    · intro Nn
      have hij : (1 / 2 : ℝ) * j ≤ i := by
        have : j ≤ 2 * i := by omega
        have : (j : ℝ) ≤ 2 * i := by exact_mod_cast this
        linarith
      have hij' : (i : ℝ) ≤ 1 * j := by
        have : (i : ℝ) ≤ j := by exact_mod_cast hi2
        linarith
      have ht := htail p hpt j i hsc hij hij' 1 le_rfl
      have ht' : (∑ ab ∈ (Finset.Icc 1 (p ^ i) ×ˢ Finset.Icc 1 (p ^ i)).filter (fun ab =>
              Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧ (1 : ℝ) < (ab.1 * ab.2 : ℝ) ∧
                (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)),
            ((ab.1.divisors.card : ℝ) ^ 2 * (ab.2.divisors.card : ℝ) ^ 2 *
              (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2))) ≤ Ct' := by
        refine ht.trans ?_
        have hpw : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
        rw [Real.one_rpow]
        have : Ct * (1 + (p : ℝ) ^ (-(1 / 4 : ℝ))) ≤ max Ct 0 * (1 + (p : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        simp only [Ct']
        nlinarith [le_max_right Ct 0]
      have hUQ : U ^ 8 ≤ (p : ℝ) ^ i := by
        rw [← hY8] at hPi
        exact le_trans (pow_le_pow_left₀ hU0 hUY 8) hPi
      have hYQ : Y₀ ≤ (p : ℝ) ^ i := hYP.trans hPi
      have hYU : Y₀ * U ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ) := by
        calc Y₀ * U ≤ Y₀ * Y₀ := mul_le_mul_of_nonneg_left hUY hY0
          _ = P1 ^ (1 / 4 : ℝ) := hYY
          _ ≤ _ := Real.rpow_le_rpow (by linarith) hPi (by norm_num)
      exact MixE.main_partial F p i (by omega) w hw U C Y₀ T₀ hU2 hC0 hUY hUQ hYQ hYU Cl' hline'
        Ct' ht' K₁ hK₁pos hK₁ Nn
    · have h1 := t1 L U Cl' Ct' hL1 hU2 hUE hlU hAa
      have h3 := t3 L U P1 p Sc K₁ hL1 hx1 hU0 hSc0 hK₁pos.le hScU hUE hxE hP1x.ge
        (le_trans (by linarith [hK0]) hAk)
      have h4 := t4 L U ((p ^ i : ℕ) : ℝ) p Sc K₁ T₀ ((T₀ / p ^ i : ℕ) : ℝ) hL1 hx1 hU0 hSc0
        hK₁pos.le hScU hUE hxE hLE hPix hPi0 (Nat.cast_nonneg _) Nat.cast_div_le hT0b
        (le_trans (by linarith [hK0]) hAk)
      have h5 := t5 L U Sc K₁ T₀ hL1 hU0 hSc0 hK₁pos.le hScU hUE hT0a (le_trans (by linarith [hK0]) hAk)
      have e : Bf i = Real.pi * U / C * (Cl' * (1 + Real.log U) * (1 + Ct')) +
          2 * (2 * Cl' * (1 + Ct')) + Sc * (((p : ℝ) - 1) * K₁ * Y₀ ^ (-(3 / 8 : ℝ))) +
          Sc * (((p : ℝ) - 1) * K₁ * (((p ^ i : ℕ) : ℝ) ^ (-(3 / 8 : ℝ)) *
            ((T₀ / p ^ i : ℕ) : ℝ) ^ (1 - 3 / 8 : ℝ) / (1 - 3 / 8))) +
          Sc * (K₁ * Real.exp (-(2 * Real.pi / C) * T₀) * (1 + 1 / (2 * Real.pi / C))) := by
        simp only [Bf]; ring
      rw [e]
      linarith
  have hBj := hBi j (by omega) le_rfl
  have hBj1 := hBi (j - 1) le_rfl (by omega)
  have hB : ∀ i ∈ ({j, j - 1} : Finset ℕ), ∀ Nn : ℕ,
      ∑ l ∈ (Finset.range Nn).filter (fun l => ¬ p ∣ l),
        ‖coeffF F l / l * (Real.exp (-(2 * Real.pi * l / C)) : ℂ) -
          (if l ∈ idx p U then lam F l / Real.sqrt l * (w (l / U) : ℂ) else 0)‖ *
        ∑ n ∈ idx p U, ‖lam F n / Real.sqrt n * (w (n / U) : ℂ)‖ * MixE.ind p i l n ≤
        if i = j then Bf j else Bf (j - 1) := by
    intro i hi Nn
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [if_pos rfl]; exact hBj.1 Nn
    · rw [Finset.mem_singleton.mp hi, if_neg (by omega)]; exact hBj1.1 Nn
  have hTA := MixF.termA F p j hp2 hj w hw U C K₁ (Bf j) (Bf (j - 1)) hU2 hC0 hK₁pos hK₁ hB
  -- the dual term
  set X := (M : ℝ) * ((p ^ j : ℕ) : ℝ) ^ 2 / C
  have hXe : X = M * Real.exp (L / 2) := by
    simp only [X, C]
    push_cast
    rw [hq, sq, ← Real.exp_add, mul_div_assoc, ← Real.exp_sub]; ring_nf
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hX1 : 1 ≤ X := by
    rw [hXe]; have := Real.one_le_exp (show 0 ≤ L / 2 by linarith); nlinarith
  have hX0 : 0 < X := by linarith
  have hXE : X ≤ Real.exp (L * (101 / 200)) := by
    rw [hXe, show L * (101 / 200) = L / 200 + L / 2 by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hAM (Real.exp_pos _).le
  set T₁ := ⌈X * L⌉₊
  have hT1a : X * L ≤ (T₁ : ℝ) := Nat.le_ceil _
  have hT1b : (T₁ : ℝ) ≤ 2 * X * L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ X * L by nlinarith); nlinarith
  have hwn : ‖wE‖ = 1 := by rcases hwE with h | h <;> simp [h]
  have hTB := MixF.termB F p j hp2 hj hpM w U X K₁ T₁ hX0 hK₁pos hK₁ wE hwn
  have hD : Real.exp (L * (199 / 400)) ≤ (p : ℝ) ^ (j / 2) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [← Real.exp_nat_mul, ← pow_mul]
    calc Real.exp ((2 : ℕ) * (L * (199 / 400))) = Real.exp (L * (1 - 1 / 200)) := by
          congr 1; push_cast; ring
      _ ≤ P1 := hP1l
      _ ≤ (p : ℝ) ^ (j / 2 * 2) := pow_le_pow_right₀ hx1 (by omega)
  have hTBs := tB L U p ((p : ℝ) ^ (j / 2)) Sc K₁ X T₁ hL1 hx1 hU0 hSc0 hK₁pos.le hScU hUE hxE hLE
    hD hX1 hXE hT1a hT1b hAk
  -- combine
  have hcop : Nat.Coprime (p ^ j) M :=
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpM)
  have hsplit : ∑ χ ∈ Xchars p j, twistedL F χ * conj (PU F w p χ U) =
      ∑ χ ∈ Xchars p j, Asum F χ C * conj (PU F w p χ U) +
      ∑ χ ∈ Xchars p j, wE * χ (M : ZMod (p ^ j)) * tau χ ^ 2 / ((p ^ j : ℕ) : ℂ) *
        Asum F χ⁻¹ X * conj (PU F w p χ U) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have hprim : χ.IsPrimitive := by
      have : χ.IsPrimitive ∧ ∀ η ∈ Delta p j, χ (η : ZMod (p ^ j)) = 1 := by
        simpa [Xchars] using hχ
      exact this.1
    rw [hafe (p ^ j) hcop χ hprim C hC0]
    ring
  rw [hsplit, add_div]
  set a1 := (∑ χ ∈ Xchars p j, Asum F χ C * conj (PU F w p χ U)) / ((Xchars p j).card : ℂ)
  set a2 := (∑ χ ∈ Xchars p j, wE * χ (M : ZMod (p ^ j)) * tau χ ^ 2 / ((p ^ j : ℕ) : ℂ) *
        Asum F χ⁻¹ X * conj (PU F w p χ U)) / ((Xchars p j).card : ℂ)
  set m := (((∑ χ ∈ Xchars p j, ‖PU F w p χ U‖ ^ 2) / (Xchars p j).card : ℝ) : ℂ)
  have hsum : ‖a1 + a2 - m‖ ≤ ‖a1 - m‖ + ‖a2‖ := by
    rw [add_sub_right_comm]; exact norm_add_le _ _
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hcoef : (p : ℝ) / (p - 1) * Bf j + 1 / (p - 1) * Bf (j - 1) ≤
      2 * (4 * Cl' * (1 + Ct') + 4) := by
    have hBm : 0 ≤ 4 * Cl' * (1 + Ct') + 4 := by positivity
    calc (p : ℝ) / (p - 1) * Bf j + 1 / (p - 1) * Bf (j - 1)
        ≤ (p : ℝ) / (p - 1) * (4 * Cl' * (1 + Ct') + 4) +
            1 / (p - 1) * (4 * Cl' * (1 + Ct') + 4) := by
          gcongr
          · exact hBj.2
          · exact hBj1.2
      _ = (p + 1) / (p - 1) * (4 * Cl' * (1 + Ct') + 4) := by field_simp
      _ ≤ 2 * (4 * Cl' * (1 + Ct') + 4) := by
          gcongr
          rw [div_le_iff₀ hp1]; linarith
  calc ‖a1 + a2 - m‖ ≤ ‖a1 - m‖ + ‖a2‖ := hsum
    _ ≤ ((p : ℝ) / (p - 1) * Bf j + 1 / (p - 1) * Bf (j - 1)) + 1 := add_le_add hTA (hTB.trans hTBs)
    _ ≤ 2 * (4 * Cl' * (1 + Ct') + 4) + 1 := by linarith

end MixG

end MixGSec

/-! ## (mix): the lower bound (L) via the amplifier -/

namespace Amp
open ArithmeticFunction

variable {M : ℕ} [NeZero M] (F : Newform M 2)

lemma lam_zero : lam F 0 = 0 := by simp [lam]

/-- `λ_f` as an arithmetic function -/
noncomputable def lamA : ArithmeticFunction ℂ := ⟨lam F, lam_zero F⟩

lemma lamA_apply (n : ℕ) : lamA F n = lam F n := rfl

lemma lam_one : lam F 1 = 1 := by
  simp [lam, coeffF, F.isNorm]

lemma lam_mul {m n : ℕ} (h : Nat.Coprime m n) : lam F (m * n) = lam F m * lam F n := by
  have hc := (Newform.toEigenform F).qExpansion_coeff_mul (Newform.toEigenform_qExpansion_coeff_one F) h
  simp only [Newform.toEigenform_toCuspForm] at hc
  unfold lam coeffF
  rw [hc]
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  ring

lemma lamA_mult : (lamA F).IsMultiplicative :=
  ⟨by rw [lamA_apply]; exact lam_one F, fun h => lam_mul F h⟩

/-- the nebentypus value `ψ(ℓ)` -/
noncomputable def psi (ℓ : ℕ) : ℂ := F.dirichletLift (ℓ : ZMod M)

lemma norm_psi_le (ℓ : ℕ) : ‖psi F ℓ‖ ≤ 1 := DirichletCharacter.norm_le_one _ _

/-- the Hecke recurrence for `λ_f` -/
lemma lam_rec {ℓ : ℕ} (hℓ : ℓ.Prime) (r : ℕ) :
    lam F (ℓ ^ (r + 2)) = lam F ℓ * lam F (ℓ ^ (r + 1)) - psi F ℓ * lam F (ℓ ^ r) := by
  have hc := (Newform.toEigenform F).qExpansion_coeff_prime_pow_add_two
    (Newform.toEigenform_qExpansion_coeff_one F) hℓ r
  simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ] at hc
  unfold lam coeffF
  rw [hc]
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  set s := Real.sqrt ℓ
  have hs : s * s = ℓ := Real.mul_self_sqrt hℓ0.le
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hℓ0).ne'
  have e1 : Real.sqrt ((ℓ ^ (r + 1) : ℕ) : ℝ) = s * Real.sqrt ((ℓ ^ r : ℕ) : ℝ) := by
    push_cast; rw [pow_succ, Real.sqrt_mul (by positivity), mul_comm]
  have e2 : Real.sqrt ((ℓ ^ (r + 2) : ℕ) : ℝ) = s * s * Real.sqrt ((ℓ ^ r : ℕ) : ℝ) := by
    push_cast
    rw [show (ℓ : ℝ) ^ (r + 2) = ℓ ^ r * ℓ * ℓ by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    ring
  have hr0 : Real.sqrt ((ℓ ^ r : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((ℓ ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hℓ.pos r
    exact (Real.sqrt_pos.mpr this).ne'
  rw [e1, e2]
  simp only [psi, Newform.dirichletLift_def]
  have hk : ((ℓ : ℂ) ^ ((2 : ℤ) - 1)) = ((s * s : ℝ) : ℂ) := by
    rw [hs]; norm_num
  rw [hk]
  push_cast
  field_simp


lemma pow_eq_prime_pow {q ℓ k m : ℕ} (hq : q.Prime) (hℓ : ℓ.Prime) (hm : 1 ≤ m)
    (h : q ^ k = ℓ ^ m) : q = ℓ ∧ k = m := by
  have hk : k ≠ 0 := by
    rintro rfl
    have : 2 ≤ ℓ ^ m := le_trans hℓ.two_le (Nat.le_self_pow (by omega) ℓ)
    simp at h; omega
  have hd : q ∣ ℓ ^ m := h ▸ dvd_pow_self q hk
  have hql : q = ℓ := (Nat.prime_dvd_prime_iff_eq hq hℓ).mp (hq.dvd_of_dvd_pow hd)
  subst hql
  exact ⟨rfl, Nat.pow_right_injective hq.two_le h⟩

/-- the local factor `1 - λ(ℓ) X + ψ(ℓ) X²` as an arithmetic function -/
noncomputable def CL (ℓ : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else if n = 1 then 1 else if n = ℓ then -lam F ℓ else
    if n = ℓ ^ 2 then psi F ℓ else 0, by simp⟩

lemma CL_apply (ℓ n : ℕ) : CL F ℓ n = if n = 0 then 0 else if n = 1 then 1 else
    if n = ℓ then -lam F ℓ else if n = ℓ ^ 2 then psi F ℓ else 0 := rfl

lemma CL_prime_pow {ℓ q : ℕ} (hℓ : ℓ.Prime) (hq : q.Prime) (k : ℕ) :
    CL F ℓ (q ^ k) = if k = 0 then 1 else if q = ℓ ∧ k = 1 then -lam F ℓ else
      if q = ℓ ∧ k = 2 then psi F ℓ else 0 := by
  rw [CL_apply]
  have hq0 : q ^ k ≠ 0 := pow_ne_zero _ hq.ne_zero
  rw [if_neg hq0]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h1 : q ^ k ≠ 1 := by
    have := Nat.one_lt_pow hk.ne' hq.one_lt; omega
  rw [if_neg h1, if_neg hk.ne']
  by_cases e1 : q ^ k = ℓ
  · have := pow_eq_prime_pow (k := k) (m := 1) hq hℓ le_rfl (by rw [pow_one]; exact e1)
    rw [if_pos e1, if_pos this]
  · rw [if_neg e1]
    have n1 : ¬ (q = ℓ ∧ k = 1) := fun h => e1 (by rw [h.1, h.2, pow_one])
    rw [if_neg n1]
    by_cases e2 : q ^ k = ℓ ^ 2
    · have := pow_eq_prime_pow hq hℓ (by norm_num) e2
      rw [if_pos e2, if_pos this]
    · rw [if_neg e2]
      have n2 : ¬ (q = ℓ ∧ k = 2) := fun h => e2 (by rw [h.1, h.2])
      rw [if_neg n2]

lemma CL_mult {ℓ : ℕ} (hℓ : ℓ.Prime) : (CL F ℓ).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [CL_apply], fun {m n} hm hn hmn => ?_⟩
  rcases eq_or_ne m 1 with rfl | hm1
  · simp [CL_apply]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [CL_apply]
  have hnot : ¬ (ℓ ∣ m ∧ ℓ ∣ n) := fun h => by
    have := Nat.dvd_gcd h.1 h.2
    rw [hmn] at this
    exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)
  have hdl : ∀ x : ℕ, x ≠ 1 → x ∣ ℓ ^ 2 → ℓ ∣ x := by
    intro x hx hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hℓ).mp hd
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact absurd (pow_zero ℓ) hx
    · exact dvd_pow_self ℓ hi0.ne'
  have hsupp : ∀ x : ℕ, x ≠ 0 → x ≠ 1 → CL F ℓ x ≠ 0 → ℓ ∣ x := by
    intro x hx hx1 h
    rw [CL_apply, if_neg hx, if_neg hx1] at h
    by_cases e1 : x = ℓ
    · rw [e1]
    · rw [if_neg e1] at h
      by_cases e2 : x = ℓ ^ 2
      · rw [e2]; exact dvd_pow_self ℓ two_ne_zero
      · rw [if_neg e2] at h; exact absurd rfl h
  have h0 : CL F ℓ (m * n) = 0 := by
    rw [CL_apply, if_neg (mul_ne_zero hm hn)]
    have hmn1 : m * n ≠ 1 := fun h => hm1 (Nat.eq_one_of_mul_eq_one_right h)
    rw [if_neg hmn1]
    have e1 : m * n ≠ ℓ := by
      intro h
      have hl2 : ℓ ∣ ℓ ^ 2 := dvd_pow_self ℓ two_ne_zero
      have hm2 : m ∣ ℓ ^ 2 := (h ▸ dvd_mul_right m n).trans hl2
      have hn2 : n ∣ ℓ ^ 2 := (h ▸ dvd_mul_left n m).trans hl2
      exact hnot ⟨hdl m hm1 hm2, hdl n hn1 hn2⟩
    have e2 : m * n ≠ ℓ ^ 2 := fun h => hnot ⟨hdl m hm1 (h ▸ dvd_mul_right m n),
      hdl n hn1 (h ▸ dvd_mul_left n m)⟩
    rw [if_neg e1, if_neg e2]
  rw [h0]
  by_cases hcm : CL F ℓ m = 0
  · rw [hcm, zero_mul]
  · by_cases hcn : CL F ℓ n = 0
    · rw [hcn, mul_zero]
    · exact absurd ⟨hsupp m hm hm1 hcm, hsupp n hn hn1 hcn⟩ hnot


/-- `λ_f(n)` restricted to `n` coprime to the primes of `S` -/
noncomputable def lamS (S : Finset ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if ∀ q ∈ S, ¬ q ∣ n then lam F n else 0, by simp [lam_zero]⟩

lemma lamS_apply (S : Finset ℕ) (n : ℕ) :
    lamS F S n = if ∀ q ∈ S, ¬ q ∣ n then lam F n else 0 := rfl

lemma lamS_mult (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) : (lamS F S).IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · rw [lamS_apply, if_pos (fun q hq h => (hS q hq).one_lt.ne' (Nat.dvd_one.mp h)), lam_one]
  · simp only [lamS_apply]
    have e : (∀ q ∈ S, ¬ q ∣ m * n) ↔ (∀ q ∈ S, ¬ q ∣ m) ∧ (∀ q ∈ S, ¬ q ∣ n) := by
      constructor
      · intro h; exact ⟨fun q hq hd => h q hq (dvd_mul_of_dvd_left hd n),
          fun q hq hd => h q hq (dvd_mul_of_dvd_right hd m)⟩
      · rintro ⟨h1, h2⟩ q hq hd
        rcases (Nat.Prime.dvd_mul (hS q hq)).mp hd with h | h
        · exact h1 q hq h
        · exact h2 q hq h
    by_cases h1 : ∀ q ∈ S, ¬ q ∣ m
    · by_cases h2 : ∀ q ∈ S, ¬ q ∣ n
      · rw [if_pos (e.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, lam_mul F hmn]
      · rw [if_neg (fun h => h2 (e.mp h).2), if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (e.mp h).1), if_neg h1, zero_mul]

/-- the amplifier `∏_{ℓ ∈ S} (1 - λ(ℓ) X_ℓ + ψ(ℓ) X_ℓ²)` as an arithmetic function -/
noncomputable def amp (S : Finset ℕ) : ArithmeticFunction ℂ := ∏ ℓ ∈ S, CL F ℓ

/-- the convolution at a prime power -/
lemma mul_prime_pow (f g : ArithmeticFunction ℂ) {q : ℕ} (hq : q.Prime) (i : ℕ) :
    (f * g) (q ^ i) = ∑ k ∈ Finset.range (i + 1), f (q ^ k) * g (q ^ (i - k)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b),
    Nat.divisors_prime_pow hq, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hk' hq.pos]

/-- one local factor removes one prime -/
lemma CL_mul_lamS {ℓ : ℕ} (hℓ : ℓ.Prime) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (hℓS : ℓ ∉ S) :
    CL F ℓ * lamS F S = lamS F (insert ℓ S) := by
  have hS' : ∀ q ∈ insert ℓ S, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact hℓ
    · exact hS q h
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ ((CL_mult F hℓ).mul (lamS_mult F S hS))
    _ (lamS_mult F _ hS')).mpr fun q i hq => ?_
  rw [mul_prime_pow _ _ hq]
  simp only [CL_prime_pow F hℓ hq]
  by_cases hql : q = ℓ
  · subst hql
    -- the values of `lamS S` along powers of `q`
    have hv : ∀ m : ℕ, lamS F S (q ^ m) = lam F (q ^ m) := by
      intro m
      rw [lamS_apply, if_pos]
      intro r hr hd
      have := (Nat.prime_dvd_prime_iff_eq (hS r hr) hℓ).mp ((hS r hr).dvd_of_dvd_pow hd)
      exact hℓS (this ▸ hr)
    simp only [hv]
    have hv' : lamS F (insert q S) (q ^ i) = if i = 0 then 1 else 0 := by
      rw [lamS_apply]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [if_pos (fun r hr hd => (hS' r hr).one_lt.ne' (Nat.dvd_one.mp (by simpa using hd))),
          pow_zero, lam_one, if_pos rfl]
      · rw [if_neg (fun h => h q (Finset.mem_insert_self _ _) (dvd_pow_self q hi.ne')),
          if_neg hi.ne']
    rw [hv']
    match i with
    | 0 => simp [lam_one]
    | 1 => simp [Finset.sum_range_succ, lam_one]
    | r + 2 =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      rw [Finset.sum_eq_zero fun k _ => by simp]
      simp only [if_neg (show r + 2 ≠ 0 by omega)]
      simp only [show r + 2 - (0 + 1 + 1) = r by omega, show r + 2 - (0 + 1) = r + 1 by omega,
        show r + 2 - 0 = r + 2 by omega]
      simp [lam_rec F hq r]
      ring
  · have hv : ∀ m : ℕ, lamS F (insert ℓ S) (q ^ m) = lamS F S (q ^ m) := by
      intro m
      simp only [lamS_apply]
      have : (∀ r ∈ insert ℓ S, ¬ r ∣ q ^ m) ↔ (∀ r ∈ S, ¬ r ∣ q ^ m) := by
        constructor
        · intro h r hr; exact h r (Finset.mem_insert_of_mem hr)
        · intro h r hr hd
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · have := (Nat.prime_dvd_prime_iff_eq hℓ hq).mp (hℓ.dvd_of_dvd_pow hd)
            exact hql this.symm
          · exact h r hr' hd
      simp only [this]
    rw [hv, Finset.sum_range_succ']
    rw [Finset.sum_eq_zero fun k _ => by
      simp [hql]]
    simp

/-- **the amplifier identity**: `amp_S * λ = λ · 1_{(n, S) = 1}` -/
lemma amp_mul_lam (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) : amp F S * lamA F = lamS F S := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [amp, Finset.prod_empty, one_mul]
    ext n; simp [lamS_apply, lamA_apply]
  | insert ℓ S hℓS ih =>
    have hS0 : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [amp, Finset.prod_insert hℓS, mul_assoc, ← amp, ih hS0]
    exact CL_mul_lamS F (hS ℓ (Finset.mem_insert_self _ _)) S hS0 hℓS


/-- the support of the amplifier -/
lemma amp_support (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (d : ℕ) (h : amp F S d ≠ 0) :
    d ∣ (∏ ℓ ∈ S, ℓ) ^ 2 := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    simp only [amp, Finset.prod_empty] at h ⊢
    rw [ArithmeticFunction.one_apply] at h
    split_ifs at h with h1
    · rw [h1]; simp
    · exact absurd rfl h
  | insert ℓ S hℓS ih =>
    have hS0 : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [amp, Finset.prod_insert hℓS, ← amp, ArithmeticFunction.mul_apply] at h
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have h1 : CL F ℓ x.1 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : amp F S x.2 ≠ 0 := right_ne_zero_of_mul hne
    have hb := ih hS0 x.2 h2
    have ha : x.1 ∣ ℓ ^ 2 := by
      rw [CL_apply] at h1
      split_ifs at h1 with e0 e1 e2 e3
      · exact absurd rfl h1
      · rw [e1]; exact one_dvd _
      · rw [e2]; exact dvd_pow_self ℓ two_ne_zero
      · rw [e3]
      · exact absurd rfl h1
    rw [← hx'.1, Finset.prod_insert hℓS, mul_pow]
    exact mul_dvd_mul ha hb

end Amp

namespace MixL
open scoped ComplexConjugate

/-- the mean square from below: diagonal minus the off-diagonal pairs -/
lemma ms_lower (p : ℕ) [hpf : Fact p.Prime] (hp : p ≠ 2) (j : ℕ) (hj : 2 ≤ j) (S : Finset ℕ)
    (hS : ∀ n ∈ S, ¬ p ∣ n) (x : ℕ → ℂ) :
    ((Xchars p j).card : ℝ) * ∑ n ∈ S, ‖x n‖ ^ 2 -
      ∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else ‖x n‖ * ‖x m‖ *
        ((p : ℝ) ^ (j - 1) * MixE.ind p j n m + (p : ℝ) ^ (j - 2) * MixE.ind p (j - 1) n m)) ≤
      ∑ χ ∈ Xchars p j, ‖∑ n ∈ S, x n * χ (n : ZMod (p ^ j))‖ ^ 2 := by
  have hpp := hpf.out
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  set X := Xchars p j
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * conj z).re := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  set c : ℕ → ℕ → ℂ := fun n m => ∑ χ ∈ X, χ (n : ZMod (p ^ j)) * conj (χ (m : ZMod (p ^ j)))
  have hχ : ∀ χ : DirichletCharacter ℂ (p ^ j), ‖∑ n ∈ S, x n * χ (n : ZMod (p ^ j))‖ ^ 2 =
      (∑ n ∈ S, ∑ m ∈ S, x n * conj (x m) * (χ (n : ZMod (p ^ j)) *
        conj (χ (m : ZMod (p ^ j))))).re := by
    intro χ
    rw [hsq, map_sum, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul]; ring
  have hexp : ∑ χ ∈ X, ‖∑ n ∈ S, x n * χ (n : ZMod (p ^ j))‖ ^ 2 =
      (∑ n ∈ S, ∑ m ∈ S, x n * conj (x m) * c n m).re := by
    simp_rw [hχ]
    rw [← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [c, Finset.mul_sum]
  have hdiag : ∀ n ∈ S, c n n = (X.card : ℂ) := by
    intro n hn
    simp only [c]
    have : ∀ χ ∈ X, χ (n : ZMod (p ^ j)) * conj (χ (n : ZMod (p ^ j))) = 1 := by
      intro χ _
      have hu : IsUnit (n : ZMod (p ^ j)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact ((Nat.Prime.coprime_iff_not_dvd hpp).mpr (hS n hn)).symm.pow_right j
      have h1 := χ.unit_norm_eq_one hu.unit
      rw [IsUnit.unit_spec] at h1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
      simp
    rw [Finset.sum_congr rfl this]; simp
  rw [hexp]
  have hsplit : ∑ n ∈ S, ∑ m ∈ S, x n * conj (x m) * c n m =
      (X.card : ℂ) * ∑ n ∈ S, ((‖x n‖ ^ 2 : ℝ) : ℂ) +
        ∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else x n * conj (x m) * c n m) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.add_sum_erase _ _ hn, ← Finset.add_sum_erase _ _ hn, if_pos rfl, zero_add,
      hdiag n hn]
    have : ∑ m ∈ S.erase n, x n * conj (x m) * c n m =
        ∑ m ∈ S.erase n, (if n = m then 0 else x n * conj (x m) * c n m) :=
      Finset.sum_congr rfl fun m hm => by rw [if_neg (Finset.ne_of_mem_erase hm).symm]
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [hsplit, Complex.add_re]
  have h1 : ((X.card : ℂ) * ∑ n ∈ S, ((‖x n‖ ^ 2 : ℝ) : ℂ)).re =
      (X.card : ℝ) * ∑ n ∈ S, ‖x n‖ ^ 2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h1]
  have h2 : -(∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else ‖x n‖ * ‖x m‖ *
        ((p : ℝ) ^ (j - 1) * MixE.ind p j n m + (p : ℝ) ^ (j - 2) * MixE.ind p (j - 1) n m))) ≤
      (∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else x n * conj (x m) * c n m)).re := by
    have hb : ‖∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else x n * conj (x m) * c n m)‖ ≤
        ∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else ‖x n‖ * ‖x m‖ *
          ((p : ℝ) ^ (j - 1) * MixE.ind p j n m + (p : ℝ) ^ (j - 2) * MixE.ind p (j - 1) n m)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      split_ifs with h
      · simp
      · rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (MixF.pair_char_bound p j hp hj n m (hS n hn) (hS m hm))
          (by positivity)
    have h3 := Complex.abs_re_le_norm
      (∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else x n * conj (x m) * c n m))
    have h4 := neg_abs_le
      (∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else x n * conj (x m) * c n m)).re
    linarith
  linarith

variable {M : ℕ} [NeZero M] (F : Newform M 2)
open MixU

lemma pair_bound_L (p i : ℕ) [hpf : Fact p.Prime] (S : Finset ℕ) (V₁ V₂ : ℝ) (h1 : 1 ≤ V₁)
    (h12 : V₁ ≤ V₂) (hS : ∀ n ∈ S, V₁ ≤ n ∧ (n : ℝ) ≤ V₂ ∧ ¬ p ∣ n)
    (hQ : V₂ ^ 8 ≤ (p : ℝ) ^ i) (L : ℝ) (hL1 : 1 ≤ L)
    (hSL : ∀ n ∈ S, ∀ q : ℕ, q.Prime → (q : ℝ) ≤ L → ¬ q ∣ n) (Cl : ℝ)
    (hline : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)))
    (Ct : ℝ)
    (htail : (∑ ab ∈ (Finset.Icc 1 (p ^ i) ×ˢ Finset.Icc 1 (p ^ i)).filter (fun ab =>
            Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧ L < (ab.1 * ab.2 : ℝ) ∧
              (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)),
          ((ab.1.divisors.card : ℝ) ^ 2 * (ab.2.divisors.card : ℝ) ^ 2 *
            (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2))) ≤ Ct) :
    ∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) *
      (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0)) ≤
      Cl * (1 + Real.log (V₂ / V₁)) * Ct := by
  classical
  have hpp := hpf.out
  have hV₂ : 1 ≤ V₂ := h1.trans h12
  -- `Cl ≥ 0`
  have hCl : 0 ≤ Cl := by
    have h := hline 1 1 le_rfl le_rfl 1 1 le_rfl le_rfl
    have h0 : 0 ≤ ∑ l ∈ (Finset.Icc 1 ⌊(1 : ℝ)⌋₊).filter (fun l : ℕ => (1 : ℝ) ≤ (l : ℝ)),
        ‖lam F (1 * l) * lam F (1 * l)‖ / l := Finset.sum_nonneg fun _ _ => by positivity
    have e : Cl * ((Nat.divisors 1).card : ℝ) ^ 2 * ((Nat.divisors 1).card : ℝ) ^ 2 *
        (1 + Real.log (1 / 1)) = Cl := by simp
    linarith
  set f : ℕ → ℕ → ℝ := fun n m => ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m)
  have hf0 : ∀ n m, 0 ≤ f n m := fun n m => by positivity
  set cond : ℕ × ℕ → Prop := fun nm =>
    ∃ η ∈ Delta p i, (nm.1 : ZMod (p ^ i)) = η * (nm.2 : ZMod (p ^ i))
  set R := (S ×ˢ S).filter (fun nm => cond nm ∧ nm.1 ≠ nm.2)
  have hL : ∑ n ∈ S, ∑ m ∈ S, (if n = m then 0 else f n m *
      (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0)) =
      ∑ nm ∈ R, f nm.1 nm.2 := by
    rw [Finset.sum_filter, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun nm _ => ?_
    simp only [cond]
    by_cases h1 : nm.1 = nm.2
    · simp [h1]
    · by_cases h2 : ∃ η ∈ Delta p i, (nm.1 : ZMod (p ^ i)) = η * (nm.2 : ZMod (p ^ i))
      · simp [h1, h2]
      · simp [h1, h2]
  rw [hL]
  set φ : ℕ × ℕ → ℕ × ℕ := fun nm => (nm.1 / Nat.gcd nm.1 nm.2, nm.2 / Nat.gcd nm.1 nm.2)
  set T := ((Finset.Icc 1 (p ^ i)) ×ˢ (Finset.Icc 1 (p ^ i))).filter (fun ab =>
    Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧ L < (ab.1 * ab.2 : ℝ) ∧
      (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ))
  have hV2Q : V₂ ^ 2 ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ) := by
    have : (V₂ ^ 8) ^ (1 / 4 : ℝ) = V₂ ^ 2 := by
      rw [show (V₂ ^ 8 : ℝ) = V₂ ^ (8 : ℝ) by norm_cast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← this]
    exact Real.rpow_le_rpow (by positivity) hQ (by norm_num)
  have hVQ : V₂ ≤ (p : ℝ) ^ i := by
    calc V₂ ≤ V₂ ^ 8 := by
          calc V₂ = V₂ ^ 1 := (pow_one _).symm
            _ ≤ V₂ ^ 8 := pow_le_pow_right₀ hV₂ (by norm_num)
      _ ≤ _ := hQ
  -- the facts about a pair in `R`
  have hR : ∀ nm ∈ R, 1 ≤ nm.1 ∧ 1 ≤ nm.2 ∧ (V₁ ≤ nm.1 ∧ (nm.1 : ℝ) ≤ V₂) ∧
      (V₁ ≤ nm.2 ∧ (nm.2 : ℝ) ≤ V₂) ∧ ¬ p ∣ nm.1 ∧ ¬ p ∣ nm.2 ∧ cond nm ∧ nm.1 ≠ nm.2 := by
    intro nm hnm
    obtain ⟨hnm, hc⟩ := Finset.mem_filter.mp hnm
    obtain ⟨hn, hm⟩ := Finset.mem_product.mp hnm
    obtain ⟨a1, a2, a3⟩ := hS _ hn
    obtain ⟨b1, b2, b3⟩ := hS _ hm
    have : (1 : ℝ) ≤ nm.1 := h1.trans a1
    have : (1 : ℝ) ≤ nm.2 := h1.trans b1
    exact ⟨by exact_mod_cast ‹(1 : ℝ) ≤ nm.1›, by exact_mod_cast ‹(1 : ℝ) ≤ nm.2›,
      ⟨a1, a2⟩, ⟨b1, b2⟩, a3, b3, hc⟩
  have hmaps : ∀ nm ∈ R, φ nm ∈ T := by
    intro nm hnm
    obtain ⟨hn1, hm1, ⟨-, hn2⟩, ⟨-, hm2⟩, hpn, hpm, ⟨η, hη, hcong⟩, hne⟩ := hR nm hnm
    obtain ⟨hnS, hmS⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hnm).1
    show (nm.1 / Nat.gcd nm.1 nm.2, nm.2 / Nat.gcd nm.1 nm.2) ∈ T
    set g := Nat.gcd nm.1 nm.2
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn1
    have hna : nm.1 = g * (nm.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hmb : nm.2 = g * (nm.2 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have ha1 : 1 ≤ nm.1 / g := Nat.div_pos (Nat.gcd_le_left _ hn1) hg
    have hb1 : 1 ≤ nm.2 / g := Nat.div_pos (Nat.gcd_le_right _ hm1) hg
    have hcop : Nat.Coprime (nm.1 / g) (nm.2 / g) := Nat.coprime_div_gcd_div_gcd hg
    have hpg : ¬ p ∣ g := fun h => hpn (h.trans (Nat.gcd_dvd_left _ _))
    have hpa : ¬ p ∣ nm.1 / g := fun h => hpn (hna ▸ dvd_mul_of_dvd_right h g)
    have hpb : ¬ p ∣ nm.2 / g := fun h => hpm (hmb ▸ dvd_mul_of_dvd_right h g)
    have hgu : IsUnit (g : ZMod (p ^ i)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact (((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpg).symm).pow_right i
    have htame : IsTame p i (((nm.1 / g : ℕ) : ℚ) / (nm.2 / g : ℕ)) := by
      refine tame_of p i _ _ hb1 hcop hpa hpb η hη ?_
      have h' : (g : ZMod (p ^ i)) * ((nm.1 / g : ℕ) : ZMod (p ^ i)) =
          (g : ZMod (p ^ i)) * ((η : ZMod (p ^ i)) * ((nm.2 / g : ℕ) : ZMod (p ^ i))) := by
        have e1 : ((nm.1 : ℕ) : ZMod (p ^ i)) = (g : ZMod (p ^ i)) * ((nm.1 / g : ℕ) : ZMod (p ^ i)) := by
          conv_lhs => rw [hna]
          push_cast; ring
        have e2 : ((nm.2 : ℕ) : ZMod (p ^ i)) = (g : ZMod (p ^ i)) * ((nm.2 / g : ℕ) : ZMod (p ^ i)) := by
          conv_lhs => rw [hmb]
          push_cast; ring
        rw [← e1, hcong, e2]; ring
      exact hgu.mul_left_cancel h'
    have hle1 : nm.1 / g ≤ nm.1 := Nat.div_le_self _ _
    have hle2 : nm.2 / g ≤ nm.2 := Nat.div_le_self _ _
    have hn' : (nm.1 : ℝ) ≤ (p : ℝ) ^ i := hn2.trans hVQ
    have hm' : (nm.2 : ℝ) ≤ (p : ℝ) ^ i := hm2.trans hVQ
    have hnQ : nm.1 ≤ p ^ i := by exact_mod_cast hn'
    have hmQ : nm.2 ≤ p ^ i := by exact_mod_cast hm'
    have hLab : L < ((nm.1 / g : ℕ) : ℝ) * ((nm.2 / g : ℕ) : ℝ) := by
      have hab_ne : nm.1 / g ≠ nm.2 / g := by
        intro h; apply hne; rw [hna, hmb, h]
      have hsmall : ∀ q : ℕ, q.Prime → q ∣ nm.1 / g ∨ q ∣ nm.2 / g → L < q := by
        intro q hq hd
        by_contra hc; push Not at hc
        rcases hd with hd | hd
        · exact hSL _ hnS q hq hc (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
        · exact hSL _ hmS q hq hc (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
      have h2 : 2 ≤ nm.1 / g ∨ 2 ≤ nm.2 / g := by omega
      rcases h2 with h2 | h2
      · have hq := Nat.minFac_prime (show nm.1 / g ≠ 1 by omega)
        have hLq := hsmall _ hq (Or.inl (Nat.minFac_dvd _))
        have : (Nat.minFac (nm.1 / g) : ℝ) ≤ ((nm.1 / g : ℕ) : ℝ) :=
          by exact_mod_cast Nat.minFac_le (by omega)
        have hb1' : (1 : ℝ) ≤ ((nm.2 / g : ℕ) : ℝ) := by exact_mod_cast hb1
        nlinarith
      · have hq := Nat.minFac_prime (show nm.2 / g ≠ 1 by omega)
        have hLq := hsmall _ hq (Or.inr (Nat.minFac_dvd _))
        have : (Nat.minFac (nm.2 / g) : ℝ) ≤ ((nm.2 / g : ℕ) : ℝ) :=
          by exact_mod_cast Nat.minFac_le (by omega)
        have ha1' : (1 : ℝ) ≤ ((nm.1 / g : ℕ) : ℝ) := by exact_mod_cast ha1
        nlinarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩,
      Finset.mem_Icc.mpr ⟨hb1, by omega⟩⟩, hcop, htame, hLab, ?_⟩
    have h1' : ((nm.1 / g : ℕ) : ℝ) ≤ V₂ := (Nat.cast_le.mpr hle1).trans hn2
    have h2' : ((nm.2 / g : ℕ) : ℝ) ≤ V₂ := (Nat.cast_le.mpr hle2).trans hm2
    calc ((nm.1 / g : ℕ) : ℝ) * ((nm.2 / g : ℕ) : ℝ) ≤ V₂ * V₂ :=
          mul_le_mul h1' h2' (Nat.cast_nonneg _) (by linarith)
      _ = V₂ ^ 2 := by ring
      _ ≤ _ := hV2Q
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set D : ℕ → ℝ := fun a => (a.divisors.card : ℝ) ^ 2
  have hlogV : 0 ≤ Real.log (V₂ / V₁) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hfib : ∀ ab ∈ T, ∑ nm ∈ R.filter (fun nm => φ nm = ab), f nm.1 nm.2 ≤
      Cl * D ab.1 * D ab.2 * (1 + Real.log (V₂ / V₁)) / Real.sqrt (ab.1 * ab.2) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨hab1, -, -⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    set H : ℝ := max 1 (V₁ / min (a : ℝ) b)
    set H' : ℝ := V₂ / max (a : ℝ) b
    set G := (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ))
    have hmin : 0 < min (a : ℝ) b := lt_min (by linarith) (by linarith)
    have hmax : 0 < max (a : ℝ) b := lt_max_of_lt_left (by linarith)
    have hsub : R.filter (fun nm => φ nm = (a, b)) ⊆ G.image (fun g => (g * a, g * b)) := by
      intro nm hnm
      obtain ⟨hnmR, hφ⟩ := Finset.mem_filter.mp hnm
      obtain ⟨hn1, hm1, ⟨hn0, hn2⟩, ⟨hm0, hm2⟩, -, -, -⟩ := hR nm hnmR
      have hφ1 : nm.1 / Nat.gcd nm.1 nm.2 = a := congrArg Prod.fst hφ
      have hφ2 : nm.2 / Nat.gcd nm.1 nm.2 = b := congrArg Prod.snd hφ
      set g := Nat.gcd nm.1 nm.2
      have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn1
      have hna : nm.1 = g * a := by rw [← hφ1, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      have hmb : nm.2 = g * b := by rw [← hφ2, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      refine Finset.mem_image.mpr ⟨g, ?_, ?_⟩
      · have hga : (g : ℝ) * a ≤ V₂ := by
          have : ((g * a : ℕ) : ℝ) ≤ V₂ := hna ▸ hn2
          push_cast at this; exact this
        have hgb : (g : ℝ) * b ≤ V₂ := by
          have : ((g * b : ℕ) : ℝ) ≤ V₂ := hmb ▸ hm2
          push_cast at this; exact this
        have hga' : V₁ ≤ (g : ℝ) * a := by
          have : V₁ ≤ ((g * a : ℕ) : ℝ) := hna ▸ hn0
          push_cast at this; exact this
        have hgb' : V₁ ≤ (g : ℝ) * b := by
          have : V₁ ≤ ((g * b : ℕ) : ℝ) := hmb ▸ hm0
          push_cast at this; exact this
        have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg, Nat.le_floor ?_⟩, ?_⟩
        · rw [le_div_iff₀ hmax]
          rcases max_choice (a : ℝ) b with h | h <;> rw [h] <;> linarith
        · refine max_le (by exact_mod_cast hg) ?_
          rw [div_le_iff₀ hmin]
          rcases min_choice (a : ℝ) b with h | h <;> rw [h] <;> linarith
      · exact Prod.ext hna.symm hmb.symm
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf0 _ _).trans ?_
    rw [Finset.sum_image (fun g _ g' _ h => by
      have := congrArg Prod.fst h
      exact Nat.eq_of_mul_eq_mul_right ha1 this)]
    have hterm : ∀ g ∈ G, f (g * a) (g * b) =
        ‖lam F (a * g) * lam F (b * g)‖ / g / Real.sqrt (a * b) := by
      intro g hg
      have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
      have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
      simp only [f]
      have hs : Real.sqrt ((g * a : ℕ) : ℝ) * Real.sqrt ((g * b : ℕ) : ℝ) =
          g * Real.sqrt (a * b) := by
        push_cast
        rw [← Real.sqrt_mul (by positivity), show (g : ℝ) * a * (g * b) = g ^ 2 * (a * b) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hg0.le]
      rw [norm_mul, mul_comm a g, mul_comm b g]
      rw [div_mul_div_comm, hs]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hsq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff_of_pos_right hsq]
    by_cases hHH : H ≤ H'
    · have hl := hline a b ha1 hb1 H H' (le_max_left _ _) hHH
      refine hl.trans ?_
      have hH0 : 0 < H := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hrat : H' / H ≤ V₂ / V₁ := by
        have hHge : V₁ / max (a : ℝ) b ≤ H :=
          le_trans (div_le_div_of_nonneg_left (by linarith) hmin (min_le_max)) (le_max_right _ _)
        rw [div_le_div_iff₀ hH0 (by linarith)]
        have : V₁ ≤ H * max (a : ℝ) b := by rwa [div_le_iff₀ hmax] at hHge
        simp only [H']
        rw [div_mul_eq_mul_div, div_le_iff₀ hmax]
        nlinarith
      have hlog : Real.log (H' / H) ≤ Real.log (V₂ / V₁) :=
        Real.log_le_log (div_pos (by linarith) hH0) hrat
      have hD : 0 ≤ Cl * D a * D b := by simp only [D]; positivity
      simp only [D] at hD ⊢
      exact mul_le_mul_of_nonneg_left (by linarith) hD
    · have hG : G = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
        obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
        have h3 : (l : ℝ) ≤ H' := by
          have := (Finset.mem_Icc.mp hl1).2
          have h4 : (l : ℝ) ≤ ⌊H'⌋₊ := by exact_mod_cast this
          exact h4.trans (Nat.floor_le (by positivity))
        exact hHH (hl2.trans h3)
      rw [hG, Finset.sum_empty]
      simp only [D]; positivity
  refine (Finset.sum_le_sum hfib).trans ?_
  have e : ∀ ab ∈ T, Cl * D ab.1 * D ab.2 * (1 + Real.log (V₂ / V₁)) / Real.sqrt (ab.1 * ab.2) =
      Cl * (1 + Real.log (V₂ / V₁)) * (D ab.1 * D ab.2 / Real.sqrt (ab.1 * ab.2)) := by
    intro ab _; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ htail
  refine Finset.sum_le_sum fun ab hab => ?_
  have h1 := (Finset.mem_filter.mp hab).2.2.2.1
  have hl : 0 ≤ Real.log ((ab.1 : ℝ) * ab.2) := Real.log_nonneg (by linarith)
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact le_mul_of_one_le_right (by simp only [D]; positivity) (by linarith)


/-- the summand `|λ_f(m)|²/m` -/
noncomputable def gsq (m : ℕ) : ℝ := ‖lam F m‖ ^ 2 / m

lemma gsq_nonneg (m : ℕ) : 0 ≤ gsq F m := by unfold gsq; positivity

lemma gsq_one : gsq F 1 = 1 := by simp [gsq, Amp.lam_one]

lemma gsq_mul {a b : ℕ} (h : Nat.Coprime a b) : gsq F (a * b) = gsq F a * gsq F b := by
  unfold gsq
  rw [Amp.lam_mul F h, norm_mul]
  push_cast
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  field_simp

/-- removing one prime from the support costs the local factor -/
lemma factor_one {ℓ : ℕ} (hℓ : ℓ.Prime) (T : Finset ℕ) (x : ℕ) (G : ℝ)
    (hG : ∀ K : ℕ, ∑ k ∈ Finset.range K, gsq F (ℓ ^ k) ≤ G) :
    ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ∀ q ∈ T, ¬ q ∣ m), gsq F m ≤
      G * ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ∀ q ∈ insert ℓ T, ¬ q ∣ m), gsq F m := by
  set A := (Finset.Icc 1 x).filter (fun m => ∀ q ∈ T, ¬ q ∣ m)
  set B := (Finset.Icc 1 x).filter (fun m => ∀ q ∈ insert ℓ T, ¬ q ∣ m)
  set φ : ℕ → ℕ × ℕ := fun m => (m.factorization ℓ, m / ℓ ^ m.factorization ℓ)
  have hspec : ∀ m ∈ A, ℓ ^ (φ m).1 * (φ m).2 = m := fun m _ => Nat.ordProj_mul_ordCompl_eq_self m ℓ
  have hmaps : ∀ m ∈ A, φ m ∈ Finset.range (x + 1) ×ˢ B := by
    intro m hm
    obtain ⟨hm1, hmT⟩ := Finset.mem_filter.mp hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm1
    have hm0 : m ≠ 0 := by omega
    have hdvd : m / ℓ ^ m.factorization ℓ ∣ m := Nat.div_dvd_of_dvd (Nat.ordProj_dvd m ℓ)
    have hpos : 0 < m / ℓ ^ m.factorization ℓ := Nat.pos_of_dvd_of_pos hdvd (by omega)
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨
      Finset.mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd (by omega) hdvd).trans h2⟩, ?_⟩⟩
    · have h3 : ℓ ^ m.factorization ℓ ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m ℓ)
      have h4 := Nat.lt_pow_self hℓ.one_lt (n := m.factorization ℓ)
      show m.factorization ℓ < x + 1
      omega
    · intro q hq hd
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hℓ.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.coprime_ordCompl hℓ hm0) hd)
      · exact hmT q hq' (hd.trans hdvd)
  have hinj : ∀ m ∈ A, ∀ m' ∈ A, φ m = φ m' → m = m' := fun m hm m' hm' h => by
    rw [← hspec m hm, ← hspec m' hm', h]
  have hg : ∀ m ∈ A, gsq F m = gsq F (ℓ ^ (φ m).1) * gsq F (φ m).2 := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
    rw [← gsq_mul F ((Nat.coprime_ordCompl hℓ hm0).pow_left _), hspec m hm]
  calc ∑ m ∈ A, gsq F m = ∑ m ∈ A, gsq F (ℓ ^ (φ m).1) * gsq F (φ m).2 := Finset.sum_congr rfl hg
    _ = ∑ y ∈ A.image φ, gsq F (ℓ ^ y.1) * gsq F y.2 := (Finset.sum_image (f := fun y : ℕ × ℕ => gsq F (ℓ ^ y.1) * gsq F y.2) hinj).symm
    _ ≤ ∑ y ∈ Finset.range (x + 1) ×ˢ B, gsq F (ℓ ^ y.1) * gsq F y.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun _ _ _ => mul_nonneg (gsq_nonneg F _) (gsq_nonneg F _)
    _ = (∑ k ∈ Finset.range (x + 1), gsq F (ℓ ^ k)) * ∑ m ∈ B, gsq F m := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ G * ∑ m ∈ B, gsq F m :=
        mul_le_mul_of_nonneg_right (hG _) (Finset.sum_nonneg fun _ _ => gsq_nonneg F _)

/-- removing a finite set of primes -/
lemma factor_all (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (G : ℕ → ℝ)
    (hG : ∀ ℓ ∈ S, ∀ K : ℕ, ∑ k ∈ Finset.range K, gsq F (ℓ ^ k) ≤ G ℓ) (x : ℕ) :
    ∑ m ∈ Finset.Icc 1 x, gsq F m ≤
      (∏ ℓ ∈ S, G ℓ) * ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ∀ q ∈ S, ¬ q ∣ m), gsq F m := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert ℓ S hℓS ih =>
    have hS0 : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hG0 : ∀ ℓ' ∈ S, ∀ K : ℕ, ∑ k ∈ Finset.range K, gsq F (ℓ' ^ k) ≤ G ℓ' :=
      fun ℓ' h => hG ℓ' (Finset.mem_insert_of_mem h)
    have hGpos : ∀ ℓ' ∈ insert ℓ S, 0 ≤ G ℓ' := by
      intro ℓ' h
      have := hG ℓ' h 1
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, gsq_one] at this
      linarith
    refine (ih hS0 hG0).trans ?_
    rw [Finset.prod_insert hℓS, mul_comm (G ℓ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun q hq =>
      hGpos q (Finset.mem_insert_of_mem hq))
    exact factor_one F (hS ℓ (Finset.mem_insert_self _ _)) S x (G ℓ) (hG ℓ (Finset.mem_insert_self _ _))


/-- **the amplified sum**: `A(χ) P_U(χ) = P°(χ) + R(χ)` -/
lemma amp_identity (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (p j : ℕ) [hpf : Fact p.Prime]
    (hpS : p ∉ S) (w : ℝ → ℝ) (hw : IsCutoff w) (U : ℝ) (hU : 0 < U)
    (χ : DirichletCharacter ℂ (p ^ j)) :
    (∑ d ∈ ((∏ ℓ ∈ S, ℓ) ^ 2).divisors, Amp.amp F S d * χ (d : ZMod (p ^ j)) / Real.sqrt d) *
        PU F w p χ U =
      ∑ m ∈ (idx p (U / 2)).filter (fun m => ∀ q ∈ S, ¬ q ∣ m),
          lam F m / Real.sqrt m * χ (m : ZMod (p ^ j)) +
      ∑ d ∈ ((∏ ℓ ∈ S, ℓ) ^ 2).divisors, Amp.amp F S d * χ (d : ZMod (p ^ j)) / Real.sqrt d *
        ∑ n ∈ (idx p U).filter (fun n : ℕ => U / 2 < (d : ℝ) * (n : ℝ)),
          lam F n / Real.sqrt n * w (n / U) * χ (n : ZMod (p ^ j)) := by
  have hpp := hpf.out
  set P := ∏ ℓ ∈ S, ℓ
  set D := (P ^ 2).divisors
  set a := Amp.amp F S
  have hP0 : P ^ 2 ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).ne_zero)
  have hpD : ∀ d ∈ D, ¬ p ∣ d := by
    intro d hd hpd
    have h1 : p ∣ P ^ 2 := hpd.trans (Nat.mem_divisors.mp hd).1
    have h2 : p ∣ P := hpp.dvd_of_dvd_pow h1
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h2
    have := (Nat.prime_dvd_prime_iff_eq hpp (hS q hq)).mp hpq
    exact hpS (this ▸ hq)
  have hD1 : ∀ d ∈ D, 1 ≤ d := fun d hd => Nat.pos_of_mem_divisors hd
  set T : ℕ → ℕ → ℂ := fun d n => a d * χ (d : ZMod (p ^ j)) / Real.sqrt d *
    (lam F n / Real.sqrt n * w (n / U) * χ (n : ZMod (p ^ j)))
  have hL : (∑ d ∈ D, a d * χ (d : ZMod (p ^ j)) / Real.sqrt d) * PU F w p χ U =
      ∑ d ∈ D, ∑ n ∈ (idx p U).filter (fun n : ℕ => ¬ U / 2 < (d : ℝ) * (n : ℝ)), T d n +
      ∑ d ∈ D, a d * χ (d : ZMod (p ^ j)) / Real.sqrt d *
        ∑ n ∈ (idx p U).filter (fun n : ℕ => U / 2 < (d : ℝ) * (n : ℝ)),
          lam F n / Real.sqrt n * w (n / U) * χ (n : ZMod (p ^ j)) := by
    unfold PU
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, add_comm]
    simp only [T]
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hL]
  congr 1
  -- the main part
  have hfib : ∀ m ∈ idx p (U / 2),
      ∑ x ∈ ((D ×ˢ idx p U).filter (fun x : ℕ × ℕ => ¬ U / 2 < (x.1 : ℝ) * x.2)).filter
          (fun x => x.1 * x.2 = m), T x.1 x.2 =
        Amp.lamS F S m / Real.sqrt m * χ (m : ZMod (p ^ j)) := by
    intro m hm
    obtain ⟨hm1, hpm⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm1
    have hmU : (m : ℝ) ≤ U / 2 := (Nat.cast_le.mpr hm2).trans (Nat.floor_le (by positivity))
    set T' : ℕ × ℕ → ℂ := fun x => a x.1 * lam F x.2 / Real.sqrt m * χ (m : ZMod (p ^ j))
    have e1 : ∀ x ∈ ((D ×ˢ idx p U).filter (fun x : ℕ × ℕ => ¬ U / 2 < (x.1 : ℝ) * x.2)).filter
        (fun x => x.1 * x.2 = m), T x.1 x.2 = T' x := by
      intro x hx
      obtain ⟨hx1, hxm⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx2, hxU⟩ := Finset.mem_filter.mp hx1
      obtain ⟨hxD, hxi⟩ := Finset.mem_product.mp hx2
      have hd1 : (1 : ℝ) ≤ x.1 := by exact_mod_cast hD1 _ hxD
      have hn0 : (0 : ℝ) ≤ x.2 := Nat.cast_nonneg _
      have hw1 : w (x.2 / U) = 1 := by
        refine hw.2.2.1 _ (by positivity) ?_
        rw [div_le_iff₀ hU]
        push Not at hxU
        nlinarith
      simp only [T, T', hw1]
      have hs : Real.sqrt x.1 * Real.sqrt x.2 = Real.sqrt m := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← hxm]; push_cast; ring_nf
      have hc : χ (x.1 : ZMod (p ^ j)) * χ (x.2 : ZMod (p ^ j)) = χ (m : ZMod (p ^ j)) := by
        rw [← map_mul, ← hxm]; push_cast; ring_nf
      rw [← hs, ← hc]
      push_cast
      ring
    rw [Finset.sum_congr rfl e1]
    have hsub : ((D ×ˢ idx p U).filter (fun x : ℕ × ℕ => ¬ U / 2 < (x.1 : ℝ) * x.2)).filter
        (fun x => x.1 * x.2 = m) ⊆ m.divisorsAntidiagonal := by
      intro x hx
      obtain ⟨-, hxm⟩ := Finset.mem_filter.mp hx
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨hxm, by omega⟩
    rw [Finset.sum_subset hsub]
    · have : ∑ x ∈ m.divisorsAntidiagonal, T' x =
          (a * Amp.lamA F) m / Real.sqrt m * χ (m : ZMod (p ^ j)) := by
        simp only [T', ArithmeticFunction.mul_apply, Amp.lamA_apply, Finset.sum_mul, Finset.sum_div]
      rw [this, Amp.amp_mul_lam F S hS]
    · intro x hx hnot
      obtain ⟨hxm, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      by_contra hT
      have ha : a x.1 ≠ 0 := by
        intro h0; apply hT; simp only [T', h0, zero_mul, zero_div]
      have hxD : x.1 ∈ D := Nat.mem_divisors.mpr ⟨Amp.amp_support F S hS _ ha, hP0⟩
      apply hnot
      have hx2pos : 0 < x.2 := Nat.pos_of_ne_zero (by rintro h; rw [h] at hxm; omega)
      have hx2m : x.2 ≤ m := by rw [← hxm]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by rintro h; rw [h, zero_mul] at hxm; omega))
      have hpx2 : ¬ p ∣ x.2 := fun h => hpm (hxm ▸ dvd_mul_of_dvd_right h _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxD, ?_⟩, ?_⟩, hxm⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx2pos, Nat.le_floor ?_⟩, hpx2⟩
        have : (x.2 : ℝ) ≤ m := by exact_mod_cast hx2m
        linarith
      · push Not
        have : ((x.1 * x.2 : ℕ) : ℝ) = (x.1 : ℝ) * x.2 := by push_cast; ring
        rw [← this, hxm]; exact hmU
  have hmaps : ∀ x ∈ (D ×ˢ idx p U).filter (fun x : ℕ × ℕ => ¬ U / 2 < (x.1 : ℝ) * x.2),
      x.1 * x.2 ∈ idx p (U / 2) := by
    intro x hx
    obtain ⟨hx2, hxU⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxD, hxi⟩ := Finset.mem_product.mp hx2
    obtain ⟨hn1, hpn⟩ := Finset.mem_filter.mp hxi
    have hn1' := (Finset.mem_Icc.mp hn1).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (hD1 _ hxD) hn1', Nat.le_floor ?_⟩, ?_⟩
    · push Not at hxU; push_cast; exact hxU
    · intro h
      rcases (Nat.Prime.dvd_mul hpp).mp h with h' | h'
      · exact hpD _ hxD h'
      · exact hpn h'
  calc ∑ d ∈ D, ∑ n ∈ (idx p U).filter (fun n : ℕ => ¬ U / 2 < (d : ℝ) * (n : ℝ)), T d n
      = ∑ x ∈ (D ×ˢ idx p U).filter (fun x : ℕ × ℕ => ¬ U / 2 < (x.1 : ℝ) * x.2), T x.1 x.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ m ∈ idx p (U / 2), ∑ x ∈ ((D ×ˢ idx p U).filter
          (fun x : ℕ × ℕ => ¬ U / 2 < (x.1 : ℝ) * x.2)).filter (fun x => x.1 * x.2 = m),
            T x.1 x.2 := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ m ∈ idx p (U / 2), Amp.lamS F S m / Real.sqrt m * χ (m : ZMod (p ^ j)) :=
        Finset.sum_congr rfl hfib
    _ = _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Amp.lamS_apply]
        split_ifs <;> simp


/-- the local factors: `∑_k |λ(ℓ^k)|²/ℓ^k ≤ 1 + K₂/ℓ` -/
lemma local_bound (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hlam : ∀ n : ℕ, 1 ≤ n → ‖lam F n‖ ≤ C₁ * (n.divisors.card : ℝ) ^ 2) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ ℓ : ℕ, ℓ.Prime → ∀ K : ℕ,
      ∑ k ∈ Finset.range K, gsq F (ℓ ^ k) ≤ 1 + K₂ / ℓ := by
  set f : ℕ → ℝ := fun k => (k : ℝ) ^ 4 * (1 / 2 : ℝ) ^ k
  have hf : Summable f := by
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 4
      (show ‖(1 / 2 : ℝ)‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
    simpa [f] using this
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  set S₀ := ∑' k, f k
  have hS₀ : 0 ≤ S₀ := by simpa using hf.sum_le_tsum (Finset.range 0) (fun k _ => hf0 k)
  refine ⟨32 * C₁ ^ 2 * S₀, by positivity, fun ℓ hℓ K => ?_⟩
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp; positivity
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [Finset.sum_range_succ', pow_zero, gsq_one]
  have hterm : ∀ k : ℕ, gsq F (ℓ ^ (k + 1)) ≤ 32 * C₁ ^ 2 / ℓ * f (k + 1) := by
    intro k
    have h1 := hlam (ℓ ^ (k + 1)) (Nat.one_le_pow _ _ hℓ.pos)
    have hd : ((ℓ ^ (k + 1)).divisors.card : ℝ) = k + 2 := by
      rw [Nat.divisors_prime_pow hℓ, Finset.card_map, Finset.card_range]; push_cast; ring
    rw [hd] at h1
    have h2 : ‖lam F (ℓ ^ (k + 1))‖ ^ 2 ≤ C₁ ^ 2 * ((k : ℝ) + 2) ^ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc ‖lam F (ℓ ^ (k + 1))‖ ^ 2 ≤ (C₁ * ((k : ℝ) + 2) ^ 2) ^ 2 := this
        _ = C₁ ^ 2 * ((k : ℝ) + 2) ^ 4 := by ring
    have h3 : ((k : ℝ) + 2) ^ 4 ≤ 16 * ((k : ℝ) + 1) ^ 4 := by
      have : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      calc ((k : ℝ) + 2) ^ 4 ≤ (2 * ((k : ℝ) + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 * ((k : ℝ) + 1) ^ 4 := by ring
    have h4 : 1 / (ℓ : ℝ) ^ (k + 1) ≤ 2 / ℓ * (1 / 2 : ℝ) ^ (k + 1) := by
      calc 1 / (ℓ : ℝ) ^ (k + 1) = (1 / ℓ) * (1 / (ℓ : ℝ)) ^ k := by
            rw [pow_succ, one_div_pow]; field_simp
        _ ≤ (1 / ℓ) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (one_div_le_one_div_of_le two_pos hℓ2) k) (by positivity)
        _ = 2 / ℓ * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    unfold gsq
    simp only [f]
    push_cast
    calc ‖lam F (ℓ ^ (k + 1))‖ ^ 2 / (ℓ : ℝ) ^ (k + 1)
        = ‖lam F (ℓ ^ (k + 1))‖ ^ 2 * (1 / (ℓ : ℝ) ^ (k + 1)) := by ring
      _ ≤ (C₁ ^ 2 * (16 * ((k : ℝ) + 1) ^ 4)) * (2 / ℓ * (1 / 2 : ℝ) ^ (k + 1)) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = 32 * C₁ ^ 2 / ℓ * (((k : ℝ) + 1) ^ 4 * (1 / 2 : ℝ) ^ (k + 1)) := by ring
  have hsum : ∑ k ∈ Finset.range K', f (k + 1) ≤ S₀ := by
    calc ∑ k ∈ Finset.range K', f (k + 1) ≤ ∑ k ∈ Finset.range (K' + 1), f k := by
          rw [Finset.sum_range_succ']; linarith [hf0 0]
      _ ≤ S₀ := hf.sum_le_tsum _ (fun k _ => hf0 k)
  calc ∑ k ∈ Finset.range K', gsq F (ℓ ^ (k + 1)) + 1
      ≤ ∑ k ∈ Finset.range K', 32 * C₁ ^ 2 / ℓ * f (k + 1) + 1 := by
        gcongr with k; exact hterm k
    _ = 32 * C₁ ^ 2 / ℓ * ∑ k ∈ Finset.range K', f (k + 1) + 1 := by rw [Finset.mul_sum]
    _ ≤ 32 * C₁ ^ 2 / ℓ * S₀ + 1 := by gcongr
    _ = 1 + 32 * C₁ ^ 2 * S₀ / ℓ := by ring

/-- the product of the local factors -/
lemma prod_local_le (S : Finset ℕ) (K₂ : ℝ) (hK₂ : 0 ≤ K₂) :
    ∏ ℓ ∈ S, (1 + K₂ / ℓ) ≤ Real.exp (K₂ * ∑ ℓ ∈ S, (1 : ℝ) / ℓ) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun ℓ _ => by positivity) fun ℓ _ => ?_
  have := Real.add_one_le_exp (K₂ * (1 / ℓ))
  rw [show K₂ / (ℓ : ℝ) = K₂ * (1 / ℓ) by ring]; linarith


lemma amp_one (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) : Amp.amp F S 1 = 1 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f 1) (Amp.amp_mul_lam F S hS)
  simp only [ArithmeticFunction.mul_apply_one, Amp.lamA_apply, Amp.lam_one, mul_one,
    Amp.lamS_apply] at h
  rw [h, if_pos (fun q hq hd => (hS q hq).one_lt.ne' (Nat.dvd_one.mp hd))]

/-- the size of the amplifier -/
lemma norm_ampSum_le (p j : ℕ) (D : Finset ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ (p ^ j)) :
    ‖∑ d ∈ D, a d * χ (d : ZMod (p ^ j)) / Real.sqrt d‖ ≤ ∑ d ∈ D, ‖a d‖ / Real.sqrt d := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)

/-- the remainder, by Cauchy–Schwarz -/
lemma rem_sq_le (p j : ℕ) (D : Finset ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ (p ^ j))
    (T : ℕ → ℂ) :
    ‖∑ d ∈ D, a d * χ (d : ZMod (p ^ j)) / Real.sqrt d * T d‖ ^ 2 ≤
      D.card * ∑ d ∈ D, (‖a d‖ / Real.sqrt d) ^ 2 * ‖T d‖ ^ 2 := by
  have h1 : ‖∑ d ∈ D, a d * χ (d : ZMod (p ^ j)) / Real.sqrt d * T d‖ ≤
      ∑ d ∈ D, ‖a d‖ / Real.sqrt d * ‖T d‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
  calc ‖∑ d ∈ D, a d * χ (d : ZMod (p ^ j)) / Real.sqrt d * T d‖ ^ 2
      ≤ (∑ d ∈ D, ‖a d‖ / Real.sqrt d * ‖T d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ D.card * ∑ d ∈ D, (‖a d‖ / Real.sqrt d * ‖T d‖) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = D.card * ∑ d ∈ D, (‖a d‖ / Real.sqrt d) ^ 2 * ‖T d‖ ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun d _ => by ring

end MixL

/-- **Rankin–Selberg** (deferred input, not a challenge target): for a newform `f`,
`∑_{n ≤ x} |λ_f(n)|²/n ≫ log x`. This follows from `∑_{n ≤ x} |λ_f(n)|² ∼ c_f x` with `c_f > 0`
by partial summation. -/
theorem rankinSelberg_lower {M : ℕ} [NeZero M] (F : Newform M 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      c * Real.log x ≤ ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ‖lam F m‖ ^ 2 / m := by
  sorry

namespace MixL
open scoped ComplexConjugate

set_option maxHeartbeats 2000000 in
/-- **(L)**: the mean square of `P_U` is `≫ log U` -/
theorem lowerL (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (hF : E.IsNewformOf F) (s β c₁ c₂ : ℝ) (hs : 1 / 3 < s ∧ s < 1) (hβ : 0 < β ∧ β < s)
    (hc : 0 < c₁ ∧ c₁ ≤ c₂) (w : ℝ → ℝ) (hw : IsCutoff w) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → ∀ U : ℝ, Ypar p β ≤ U → U ≤ Zpar p β →
        c * Real.log U ≤ (∑ χ ∈ Xchars p j, ‖PU F w p χ U‖ ^ 2) / (Xchars p j).card := by
  obtain ⟨Cl, hline⟩ := line_bound E F hF
  obtain ⟨Ct, Pt, htail⟩ := tail s c₁ c₂ (1 / 2) 1 hs hc ⟨by norm_num, by norm_num⟩
  obtain ⟨Ku, hKu, Pu, hupper⟩ := MixU.upper E F hF s c₁ c₂ hs hc
  obtain ⟨C₁, hC₁, hlam⟩ := Up4A.lam_bound F hF
  obtain ⟨K₂, hK₂, hloc⟩ := local_bound F C₁ hC₁ hlam
  obtain ⟨cR, hcR, x₀, hRS⟩ := rankinSelberg_lower F
  set Cl' := max Cl 0
  set Ct' := max Ct 0
  have hCl' : 0 ≤ Cl' := le_max_right _ _
  have hCt' : 0 ≤ Ct' := le_max_right _ _
  have hline' : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl' * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)) := by
    intro a b ha hb H H' hH hHH
    refine (hline a b ha hb H H' hH hHH).trans ?_
    have : 0 ≤ (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)) := by
      have : 0 ≤ Real.log (H' / H) :=
        Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
      positivity
    have e : ∀ c : ℝ, c * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 *
        (1 + Real.log (H' / H)) = c * ((a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 *
        (1 + Real.log (H' / H))) := fun c => by ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  -- the choice of `L`
  set PiL : ℝ → ℝ := fun L => Real.exp (K₂ * (Real.log (Real.log L) + Real.log 2))
  set ε := cR / (32 * (Cl' * Ct' + 1) * Real.exp (K₂ * Real.log 2))
  have hε : 0 < ε := by positivity
  obtain ⟨L, hL50, hLb⟩ := ((Filter.eventually_ge_atTop (Real.exp 50)).and
    ((isLittleO_log_rpow_rpow_atTop K₂ (show (0 : ℝ) < 1 / 4 by norm_num)).bound hε)).exists
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL50
  have hlogL : 50 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; exact hL50
  have hL1 : 1 ≤ L := le_trans (Real.one_le_exp (by norm_num)) hL50
  have hPi : 32 * Cl' * Ct' * PiL L ≤ cR * L ^ (1 / 4 : ℝ) := by
    have h1 : PiL L = Real.exp (K₂ * Real.log 2) * Real.log L ^ K₂ := by
      simp only [PiL]
      rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]; ring_nf
    have h2 : Real.log L ^ K₂ ≤ ε * L ^ (1 / 4 : ℝ) := by
      have := hLb
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
        abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at this
      exact this
    rw [h1]
    have hE : 0 < Real.exp (K₂ * Real.log 2) := Real.exp_pos _
    calc 32 * Cl' * Ct' * (Real.exp (K₂ * Real.log 2) * Real.log L ^ K₂)
        ≤ 32 * Cl' * Ct' * (Real.exp (K₂ * Real.log 2) * (ε * L ^ (1 / 4 : ℝ))) := by gcongr
      _ = cR * L ^ (1 / 4 : ℝ) * (Cl' * Ct' / (Cl' * Ct' + 1)) := by
          simp only [ε]; field_simp
      _ ≤ cR * L ^ (1 / 4 : ℝ) := by
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [div_le_one (by positivity)]; linarith
  have hPi1 : 1 ≤ PiL L := Real.one_le_exp (by
    have : 0 ≤ Real.log (Real.log L) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity)
  -- the amplifier data
  set SL := Nat.primesLE ⌊L⌋₊
  have hSL : ∀ q ∈ SL, q.Prime := fun q hq => (Nat.mem_primesLE.mp hq).2
  set P := ∏ ℓ ∈ SL, ℓ
  set D := (P ^ 2).divisors
  set a := Amp.amp F SL
  set B := ∑ d ∈ D, ‖a d‖ / Real.sqrt d
  have hP0 : P ^ 2 ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun q hq => (hSL q hq).ne_zero)
  have hB1 : 1 ≤ B := by
    have h1 : (1 : ℕ) ∈ D := Nat.mem_divisors.mpr ⟨one_dvd _, hP0⟩
    have := Finset.single_le_sum (f := fun d => ‖a d‖ / Real.sqrt d) (fun d _ => by positivity) h1
    simpa [a, amp_one F SL hSL] using this
  set RL := (D.card : ℝ) * ∑ d ∈ D, (‖a d‖ / Real.sqrt d) ^ 2 * (Ku * (1 + Real.log (2 * d)))
  have hRL : 0 ≤ RL := by
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun d hd => ?_)
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have : 0 ≤ Real.log (2 * d) := Real.log_nonneg (by linarith)
    positivity
  set Θ := 8 * RL * PiL L / cR + 2 * Real.log 2 + 1 + Real.log (2 * (P ^ 2 : ℕ)) + Real.log (2 * |x₀|+2)
  have hΘ1 : 1 ≤ Θ := by
    have h1 : 0 ≤ 8 * RL * PiL L / cR := by positivity
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log (2 * (P ^ 2 : ℕ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (P ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hP0
      linarith)
    have h4 : 0 ≤ Real.log (2 * |x₀| + 2) := Real.log_nonneg (by have := abs_nonneg x₀; linarith)
    simp only [Θ]; linarith
  obtain ⟨Nsc, hNsc⟩ := MixG.ev_scale s β c₁ 0 (by linarith) hβ.2 hc.1
  obtain ⟨NΘ, hNΘ⟩ := AsymAux.ev_nat (AsymAux.ev_rpow_ge (β / 2) Θ (by linarith))
  set P₀ := max (max (max Pt Pu) (max Nsc NΘ)) (max (⌈L⌉₊ + 1) (⌈K₂⌉₊ + 3))
  refine ⟨cR / (16 * PiL L * B ^ 2), by positivity, P₀, fun p hpf hP j hj hsc U hYU hUZ => ?_⟩
  have hpp := hpf.out
  have hpt : Pt ≤ p := le_trans (by simp [P₀]) hP
  have hpu : Pu ≤ p := le_trans (by simp [P₀]) hP
  have hpN : Nsc ≤ p := le_trans (by simp [P₀]) hP
  have hpΘ : NΘ ≤ p := le_trans (by simp [P₀]) hP
  have hpL' : ⌈L⌉₊ + 1 ≤ p := le_trans (by simp [P₀]) hP
  have hpK' : ⌈K₂⌉₊ + 3 ≤ p := le_trans (by simp [P₀]) hP
  have hp3 : 3 ≤ p := by omega
  have hp2 : p ≠ 2 := by omega
  have hx3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hx1 : (1 : ℝ) ≤ p := by linarith
  have hx0 : (0 : ℝ) < p := by linarith
  have hpLr : L < p := by
    have h1 : L ≤ ⌈L⌉₊ := Nat.le_ceil L
    have h2 : ((⌈L⌉₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hpL'
    push_cast at h2; linarith
  have hpK : K₂ ≤ p := by
    have h1 : K₂ ≤ ⌈K₂⌉₊ := Nat.le_ceil K₂
    have h2 : ((⌈K₂⌉₊ + 3 : ℕ) : ℝ) ≤ p := by exact_mod_cast hpK'
    push_cast at h2; linarith
  have hpSL : p ∉ SL := by
    intro h
    have := (Nat.mem_primesLE.mp h).1
    have h2 : (p : ℝ) ≤ ⌊L⌋₊ := by exact_mod_cast this
    linarith [Nat.floor_le hL0.le]
  -- `U`
  have hΘU : Θ ≤ Real.log U := by
    have h1 : Θ ≤ (p : ℝ) ^ (β / 2) := hNΘ p hpΘ
    have h2 : Real.log (Ypar p β) ≤ Real.log U :=
      Real.log_le_log (Real.exp_pos _) hYU
    have h3 : Real.log (Ypar p β) = (p : ℝ) ^ (β / 2) := by simp [Ypar]
    linarith
  have hU0 : 0 < U := lt_of_lt_of_le (Real.exp_pos _) hYU
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlP : 0 ≤ Real.log (2 * (P ^ 2 : ℕ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (P ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hP0
    linarith)
  have hlx : 0 ≤ Real.log (2 * |x₀| + 2) := Real.log_nonneg (by have := abs_nonneg x₀; linarith)
  have hR0 : 0 ≤ 8 * RL * PiL L / cR := by positivity
  have hUP : 2 * ((P ^ 2 : ℕ) : ℝ) ≤ U := by
    have : Real.log (2 * (P ^ 2 : ℕ)) ≤ Real.log U := by simp only [Θ] at hΘU; linarith
    exact (Real.log_le_log_iff (by positivity) hU0).mp this
  have hUx : 2 * |x₀| + 2 ≤ U := by
    have : Real.log (2 * |x₀| + 2) ≤ Real.log U := by simp only [Θ] at hΘU; linarith
    exact (Real.log_le_log_iff (by positivity) hU0).mp this
  have hU2 : 2 ≤ U := by have := abs_nonneg x₀; linarith
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  -- scale: `U^8 ≤ p^{j-1}`
  set Lq := Real.log ((p : ℝ) ^ j)
  obtain ⟨hLq1, hxE, hβE, -, -⟩ := hNsc p hpN Lq hsc.1
  have hq : (p : ℝ) ^ j = Real.exp Lq := (Real.exp_log (by positivity)).symm
  have hUE : U ≤ Real.exp (Lq / 200) := hUZ.trans (Real.exp_le_exp.mpr hβE)
  set P1 := (p : ℝ) ^ (j - 1)
  have hP1x : P1 * p = Real.exp Lq := by rw [← hq, ← pow_succ]; congr 1; omega
  have hP1l : Real.exp (Lq * (1 - 1 / 200)) ≤ P1 := by
    rw [mul_sub, mul_one, Real.exp_sub, div_le_iff₀ (Real.exp_pos _), ← hP1x]
    gcongr; rw [show Lq * (1 / 200) = Lq / 200 by ring]; exact hxE
  have hU8 : U ^ 8 ≤ P1 := by
    calc U ^ 8 ≤ Real.exp (Lq / 200) ^ 8 := pow_le_pow_left₀ hU0.le hUE 8
      _ = Real.exp (8 * (Lq / 200)) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (Lq * (1 - 1 / 200)) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ P1 := hP1l
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  set X := Xchars p j
  have hcard : ((X.card : ℕ) : ℝ) = (p : ℝ) ^ (j - 2) * (p - 1) := by
    rw [(Xchars_facts p hp2 j hj).1]; push_cast [Nat.cast_sub hpp.one_le]; ring
  have hN0 : (0 : ℝ) < X.card := by
    rw [hcard]; have : (0 : ℝ) < p - 1 := by linarith
    positivity
  set S' := (idx p (U / 2)).filter (fun m => ∀ q ∈ SL, ¬ q ∣ m)
  have hS'p : ∀ n ∈ S', ¬ p ∣ n := fun n hn =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
  set Sd : ℕ → DirichletCharacter ℂ (p ^ j) → ℂ := fun d χ =>
    ∑ n ∈ (idx p U).filter (fun n : ℕ => U / 2 < (d : ℝ) * (n : ℝ)),
      lam F n / Real.sqrt n * w (n / U) * χ (n : ZMod (p ^ j))
  -- (i) the upper bound for the mean square of `P°`
  have hPo : ∀ χ ∈ X, ‖∑ m ∈ S', lam F m / Real.sqrt m * χ (m : ZMod (p ^ j))‖ ^ 2 ≤
      2 * B ^ 2 * ‖PU F w p χ U‖ ^ 2 +
        2 * ((D.card : ℝ) * ∑ d ∈ D, (‖a d‖ / Real.sqrt d) ^ 2 * ‖Sd d χ‖ ^ 2) := by
    intro χ _
    have hid := amp_identity F SL hSL p j hpSL w hw U hU0 χ
    set Aχ := ∑ d ∈ D, a d * χ (d : ZMod (p ^ j)) / Real.sqrt d
    set Rχ := ∑ d ∈ D, a d * χ (d : ZMod (p ^ j)) / Real.sqrt d * Sd d χ
    have e : ∑ m ∈ S', lam F m / Real.sqrt m * χ (m : ZMod (p ^ j)) = Aχ * PU F w p χ U - Rχ := by
      rw [hid]; ring
    rw [e]
    have hA : ‖Aχ‖ ≤ B := norm_ampSum_le p j D a χ
    have hR := rem_sq_le p j D a χ (fun d => Sd d χ)
    have h1 : ‖Aχ * PU F w p χ U - Rχ‖ ^ 2 ≤ 2 * ‖Aχ * PU F w p χ U‖ ^ 2 + 2 * ‖Rχ‖ ^ 2 := by
      have := norm_sub_le (Aχ * PU F w p χ U) Rχ
      nlinarith [norm_nonneg (Aχ * PU F w p χ U - Rχ), norm_nonneg (Aχ * PU F w p χ U),
        norm_nonneg Rχ, sq_nonneg (‖Aχ * PU F w p χ U‖ - ‖Rχ‖)]
    have h2 : ‖Aχ * PU F w p χ U‖ ^ 2 ≤ B ^ 2 * ‖PU F w p χ U‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA 2) (by positivity)
    linarith
  -- (ii) the remainder on average
  have hRavg : ∑ χ ∈ X, ((D.card : ℝ) * ∑ d ∈ D, (‖a d‖ / Real.sqrt d) ^ 2 * ‖Sd d χ‖ ^ 2) ≤
      X.card * RL := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [RL]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [← Finset.mul_sum, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hdP : (d : ℝ) ≤ (P ^ 2 : ℕ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) (Nat.mem_divisors.mp hd).1
    have hV1 : 1 ≤ U / (2 * d) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hV12 : U / (2 * d) ≤ U := div_le_self hU0.le (by linarith)
    have hup := hupper p hpu j hj hsc (U / (2 * d)) U hV1 hV12 hU8
      ((idx p U).filter (fun n : ℕ => U / 2 < (d : ℝ) * (n : ℝ))) (fun n hn => by
        obtain ⟨hn1, hlt⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn2, hpn⟩ := Finset.mem_filter.mp hn1
        refine ⟨?_, ?_, hpn⟩
        · rw [div_le_iff₀ (by positivity)]; linarith
        · exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hn2).2).trans (Nat.floor_le hU0.le))
      (fun n => (w (n / U) : ℂ)) (fun n => by
        have := hw.2.1 (n / U) (by positivity)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
    have hratio : U / (U / (2 * d)) = 2 * d := by field_simp
    rw [hratio, div_le_iff₀ hN0] at hup
    calc ∑ χ ∈ X, ‖Sd d χ‖ ^ 2 ≤ Ku * (1 + Real.log (2 * d)) * X.card := hup
      _ = X.card * (Ku * (1 + Real.log (2 * d))) := by ring
  have hPoAvg : ∑ χ ∈ X, ‖∑ m ∈ S', lam F m / Real.sqrt m * χ (m : ZMod (p ^ j))‖ ^ 2 ≤
      2 * B ^ 2 * ∑ χ ∈ X, ‖PU F w p χ U‖ ^ 2 + 2 * (X.card * RL) := by
    calc _ ≤ ∑ χ ∈ X, (2 * B ^ 2 * ‖PU F w p χ U‖ ^ 2 +
          2 * ((D.card : ℝ) * ∑ d ∈ D, (‖a d‖ / Real.sqrt d) ^ 2 * ‖Sd d χ‖ ^ 2)) :=
          Finset.sum_le_sum hPo
      _ = 2 * B ^ 2 * ∑ χ ∈ X, ‖PU F w p χ U‖ ^ 2 + 2 * ∑ χ ∈ X, ((D.card : ℝ) *
          ∑ d ∈ D, (‖a d‖ / Real.sqrt d) ^ 2 * ‖Sd d χ‖ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by linarith [hRavg]
  -- (iii) the mean square of `P°` from below
  have hnx : ∀ n : ℕ, ‖lam F n / (Real.sqrt n : ℂ)‖ = ‖lam F n‖ / Real.sqrt n := fun n => by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hms := ms_lower p hp2 j hj S' hS'p (fun n => lam F n / Real.sqrt n)
  set O : ℕ → ℝ := fun i => ∑ n ∈ S', ∑ m ∈ S', (if n = m then 0 else
    ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) *
      (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0))
  have hoff : ∑ n ∈ S', ∑ m ∈ S', (if n = m then 0 else
      ‖lam F n / (Real.sqrt n : ℂ)‖ * ‖lam F m / (Real.sqrt m : ℂ)‖ *
        ((p : ℝ) ^ (j - 1) * MixE.ind p j n m + (p : ℝ) ^ (j - 2) * MixE.ind p (j - 1) n m)) =
      (p : ℝ) ^ (j - 1) * O j + (p : ℝ) ^ (j - 2) * O (j - 1) := by
    simp only [O, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hnx, hnx]
    simp only [MixE.ind]
    split_ifs <;> ring
  rw [hoff] at hms
  -- (iv) the off-diagonal
  have hOi : ∀ i : ℕ, j - 1 ≤ i → i ≤ j → 0 ≤ O i ∧
      O i ≤ Cl' * (1 + Real.log U) * (2 * Ct' * L ^ (-(1 / 4 : ℝ))) := by
    intro i hi1 hi2
    constructor
    · refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
      split_ifs <;> positivity
    have hij : (1 / 2 : ℝ) * j ≤ i := by
      have : j ≤ 2 * i := by omega
      have : (j : ℝ) ≤ 2 * i := by exact_mod_cast this
      linarith
    have hij' : (i : ℝ) ≤ 1 * j := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hi2
      linarith
    have ht := htail p hpt j i hsc hij hij' L hL1
    have hpw : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ L ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL0 hpLr.le (by norm_num)
    have ht' : Ct * (L ^ (-(1 / 4 : ℝ)) + (p : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        2 * Ct' * L ^ (-(1 / 4 : ℝ)) := by
      have h0 : 0 ≤ L ^ (-(1 / 4 : ℝ)) + (p : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
      calc Ct * (L ^ (-(1 / 4 : ℝ)) + (p : ℝ) ^ (-(1 / 4 : ℝ)))
          ≤ Ct' * (L ^ (-(1 / 4 : ℝ)) + (p : ℝ) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) h0
        _ ≤ Ct' * (L ^ (-(1 / 4 : ℝ)) + L ^ (-(1 / 4 : ℝ))) := by gcongr
        _ = 2 * Ct' * L ^ (-(1 / 4 : ℝ)) := by ring
    have hQi : (U / 2) ^ 8 ≤ (p : ℝ) ^ i := by
      calc (U / 2) ^ 8 ≤ U ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
        _ ≤ P1 := hU8
        _ ≤ (p : ℝ) ^ i := pow_le_pow_right₀ hx1 hi1
    have hS'mem : ∀ n ∈ S', (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ U / 2 ∧ ¬ p ∣ n := by
      intro n hn
      obtain ⟨hn1, -⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn2, hpn⟩ := Finset.mem_filter.mp hn1
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn2
      exact ⟨by exact_mod_cast h1, (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity)), hpn⟩
    have hSLn : ∀ n ∈ S', ∀ q : ℕ, q.Prime → (q : ℝ) ≤ L → ¬ q ∣ n := by
      intro n hn q hq hqL
      have hqS : q ∈ SL := Nat.mem_primesLE.mpr ⟨Nat.le_floor hqL, hq⟩
      exact (Finset.mem_filter.mp hn).2 q hqS
    have hpb := pair_bound_L F p i S' 1 (U / 2) le_rfl (by linarith) hS'mem hQi L hL1 hSLn Cl'
      hline' _ (ht.trans ht')
    have hlg : Real.log (U / 2 / 1) ≤ Real.log U := by
      rw [div_one]; exact Real.log_le_log (by positivity) (by linarith)
    calc O i ≤ Cl' * (1 + Real.log (U / 2 / 1)) * (2 * Ct' * L ^ (-(1 / 4 : ℝ))) := hpb
      _ ≤ Cl' * (1 + Real.log U) * (2 * Ct' * L ^ (-(1 / 4 : ℝ))) := by gcongr
  -- (v) the diagonal
  have hSL' : ∀ q ∈ insert p SL, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact hpp
    · exact hSL q h
  have hS'eq : S' = (Finset.Icc 1 ⌊U / 2⌋₊).filter (fun m => ∀ q ∈ insert p SL, ¬ q ∣ m) := by
    ext m
    simp only [S', idx, Finset.mem_filter, Finset.forall_mem_insert]
    tauto
  have hdiag : ∑ n ∈ S', ‖lam F n / (Real.sqrt n : ℂ)‖ ^ 2 = ∑ n ∈ S', gsq F n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hnx, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; rfl
  have hfa := factor_all F (insert p SL) hSL' (fun ℓ => 1 + K₂ / ℓ)
    (fun ℓ hℓ K => hloc ℓ (hSL' ℓ hℓ) K) ⌊U / 2⌋₊
  rw [← hS'eq] at hfa
  have hRSU := hRS (U / 2) (by have := le_abs_self x₀; linarith)
  have hGt : ∏ ℓ ∈ insert p SL, (1 + K₂ / ℓ) ≤ 2 * PiL L := by
    rw [Finset.prod_insert hpSL]
    have h1 : 1 + K₂ / p ≤ 2 := by
      have : K₂ / p ≤ 1 := by rw [div_le_one hx0]; exact hpK
      linarith
    have h2 := prod_local_le SL K₂ hK₂
    have h3 := TauCeti.sum_primesLE_one_div_le_log_log_add_log_two hL50
    have h4 : Real.exp (K₂ * ∑ ℓ ∈ SL, (1 : ℝ) / ℓ) ≤ PiL L :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h3 hK₂)
    have h5 : 0 ≤ ∏ ℓ ∈ SL, (1 + K₂ / (ℓ : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
    exact mul_le_mul h1 (h2.trans h4) h5 (by norm_num)
  set dg := ∑ n ∈ S', gsq F n
  have hdg0 : 0 ≤ dg := Finset.sum_nonneg fun _ _ => gsq_nonneg F _
  have hF1 : cR * Real.log (U / 2) ≤ 2 * PiL L * dg := by
    have : ∑ m ∈ Finset.Icc 1 ⌊U / 2⌋₊, ‖lam F m‖ ^ 2 / m = ∑ m ∈ Finset.Icc 1 ⌊U / 2⌋₊, gsq F m :=
      rfl
    rw [this] at hRSU
    calc cR * Real.log (U / 2) ≤ ∑ m ∈ Finset.Icc 1 ⌊U / 2⌋₊, gsq F m := hRSU
      _ ≤ (∏ ℓ ∈ insert p SL, (1 + K₂ / ℓ)) * dg := hfa
      _ ≤ 2 * PiL L * dg := mul_le_mul_of_nonneg_right hGt hdg0
  -- final arithmetic
  obtain ⟨hOj0, hOj⟩ := hOi j (by omega) le_rfl
  obtain ⟨hOj10, hOj1⟩ := hOi (j - 1) le_rfl (by omega)
  set y := Real.log U
  set Ω := Cl' * (1 + y) * (2 * Ct' * L ^ (-(1 / 4 : ℝ)))
  set m2 := (∑ χ ∈ X, ‖PU F w p χ U‖ ^ 2) / X.card
  have ht0 : (0 : ℝ) < (p : ℝ) ^ (j - 2) := by positivity
  have hpj : (p : ℝ) ^ (j - 1) = p * (p : ℝ) ^ (j - 2) := by rw [← pow_succ']; congr 1; omega
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  -- divide `hms` by `|𝒳|`
  have hmain : dg - (p / (p - 1) * O j + 1 / (p - 1) * O (j - 1)) ≤ 2 * B ^ 2 * m2 + 2 * RL := by
    have h1 := hms.trans hPoAvg
    rw [hdiag, hpj, hcard] at h1
    have hX : ∑ χ ∈ X, ‖PU F w p χ U‖ ^ 2 = m2 * ((p : ℝ) ^ (j - 2) * (p - 1)) := by
      simp only [m2]; rw [hcard]; field_simp
    rw [hX] at h1
    have hpos : (0 : ℝ) < (p : ℝ) ^ (j - 2) * (p - 1) := by positivity
    have e : dg - (p / (p - 1) * O j + 1 / (p - 1) * O (j - 1)) =
        ((p : ℝ) ^ (j - 2) * (p - 1) * dg - (p * (p : ℝ) ^ (j - 2) * O j +
          (p : ℝ) ^ (j - 2) * O (j - 1))) / ((p : ℝ) ^ (j - 2) * (p - 1)) := by
      field_simp
    rw [e, div_le_iff₀ hpos]
    have e2 : (2 * B ^ 2 * m2 + 2 * RL) * ((p : ℝ) ^ (j - 2) * (p - 1)) =
        2 * B ^ 2 * (m2 * ((p : ℝ) ^ (j - 2) * (p - 1))) + 2 * ((p : ℝ) ^ (j - 2) * (p - 1) * RL) := by
      ring
    rw [e2]; linarith
  have hoffb : p / (p - 1) * O j + 1 / (p - 1) * O (j - 1) ≤ 2 * Ω := by
    have h1 : (p : ℝ) / (p - 1) ≤ 3 / 2 := by rw [div_le_iff₀ hp1]; linarith
    have h2 : (1 : ℝ) / (p - 1) ≤ 1 / 2 := by rw [div_le_iff₀ hp1]; linarith
    have hy0 : 0 ≤ 1 + y := by linarith
    have h3 : 0 ≤ Ω := by positivity
    calc p / (p - 1) * O j + 1 / (p - 1) * O (j - 1) ≤ 3 / 2 * O j + 1 / 2 * O (j - 1) := by
          gcongr
      _ ≤ 3 / 2 * Ω + 1 / 2 * Ω := by gcongr
      _ = 2 * Ω := by ring
  -- `2Ω ≤ cR (1 + y)/(8 PiL)`
  have hΩ : 2 * Ω * (8 * PiL L) ≤ cR * (1 + y) := by
    have hL4 : L ^ (-(1 / 4 : ℝ)) * L ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hL0]; norm_num
    have e : 2 * Ω * (8 * PiL L) =
        (32 * Cl' * Ct' * PiL L) * L ^ (-(1 / 4 : ℝ)) * (1 + y) := by simp only [Ω]; ring
    rw [e]
    have hy : 0 ≤ 1 + y := by linarith
    calc (32 * Cl' * Ct' * PiL L) * L ^ (-(1 / 4 : ℝ)) * (1 + y)
        ≤ (cR * L ^ (1 / 4 : ℝ)) * L ^ (-(1 / 4 : ℝ)) * (1 + y) := by gcongr
      _ = cR * (1 + y) := by rw [mul_assoc cR, mul_comm (L ^ (1 / 4 : ℝ)), hL4]; ring
  -- the threshold
  have hy2 : Real.log (U / 2) = y - Real.log 2 := Real.log_div hU0.ne' two_ne_zero
  rw [hy2] at hF1
  have hΘy : 8 * RL * PiL L / cR + 2 * Real.log 2 + 1 ≤ y := by
    simp only [Θ] at hΘU; linarith
  have hκ : cR * (8 * RL * PiL L / cR) = 8 * RL * PiL L := by field_simp
  have hPi0 : 0 < PiL L := by linarith
  -- combine: `16 PiL B² m2 ≥ cR y`
  have hfin : cR * y ≤ 16 * PiL L * B ^ 2 * m2 := by
    have a1 : cR * (8 * RL * PiL L / cR + 2 * Real.log 2 + 1) ≤ cR * y :=
      mul_le_mul_of_nonneg_left hΘy hcR.le
    rw [mul_add, mul_add, hκ] at a1
    have a2 : PiL L * (dg - 2 * Ω) ≤ PiL L * (2 * B ^ 2 * m2 + 2 * RL) :=
      mul_le_mul_of_nonneg_left (by linarith) hPi0.le
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end MixL

namespace MixL

/-- `U⁸ ≤ p^{j-1}` for `U ≤ Z`, under (scale) -/
lemma U8_le (s β c₁ c₂ : ℝ) (hs : 1 / 3 < s ∧ s < 1) (hβ : 0 < β ∧ β < s) (hc : 0 < c₁ ∧ c₁ ≤ c₂) :
    ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p → ∀ j : ℕ, 2 ≤ j → InScale s c₁ c₂ p j →
      ∀ U : ℝ, 0 < U → U ≤ Zpar p β → U ^ 8 ≤ (p : ℝ) ^ (j - 1) := by
  obtain ⟨Nsc, hNsc⟩ := MixG.ev_scale s β c₁ 0 (by linarith) hβ.2 hc.1
  refine ⟨Nsc, fun p hpf hpN j hj hsc U hU0 hUZ => ?_⟩
  have hpp := hpf.out
  have hx1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
  set Lq := Real.log ((p : ℝ) ^ j)
  obtain ⟨hLq1, hxE, hβE, -, -⟩ := hNsc p hpN Lq hsc.1
  have hq : (p : ℝ) ^ j = Real.exp Lq := (Real.exp_log (by positivity)).symm
  have hUE : U ≤ Real.exp (Lq / 200) := hUZ.trans (Real.exp_le_exp.mpr hβE)
  set P1 := (p : ℝ) ^ (j - 1)
  have hP1x : P1 * p = Real.exp Lq := by rw [← hq, ← pow_succ]; congr 1; omega
  have hP1l : Real.exp (Lq * (1 - 1 / 200)) ≤ P1 := by
    rw [mul_sub, mul_one, Real.exp_sub, div_le_iff₀ (Real.exp_pos _), ← hP1x]
    gcongr; rw [show Lq * (1 / 200) = Lq / 200 by ring]; exact hxE
  calc U ^ 8 ≤ Real.exp (Lq / 200) ^ 8 := pow_le_pow_left₀ hU0.le hUE 8
    _ = Real.exp (8 * (Lq / 200)) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp (Lq * (1 - 1 / 200)) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ P1 := hP1l

end MixL

open scoped ComplexConjugate in
/-- §4, (mix): `𝔼_χ |P_U|² ≍ log U` and `𝔼_χ L(E,χ,1) \overline{P_U(χ)} = 𝔼_χ |P_U|² + O(1)`,
for `U = Y, Z` (under (scale), `0 < β < s`). -/
theorem mix (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (hF : E.IsNewformOf F) (s β c₁ c₂ : ℝ) (hs : 1 / 3 < s ∧ s < 1) (hβ : 0 < β ∧ β < s)
    (hc : 0 < c₁ ∧ c₁ ≤ c₂) (w : ℝ → ℝ) (hw : IsCutoff w) :
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → ∀ U ∈ ({Ypar p β, Zpar p β} : Set ℝ),
        let m2 := (∑ χ ∈ Xchars p j, ‖PU F w p χ U‖ ^ 2) / (Xchars p j).card
        (Real.log U / C ≤ m2 ∧ m2 ≤ C * Real.log U) ∧
          ‖(∑ χ ∈ Xchars p j, twistedL F χ * (starRingEnd ℂ) (PU F w p χ U)) /
              (Xchars p j).card - m2‖ ≤ C := by
  obtain ⟨cL, hcL, PL, hlow⟩ := MixL.lowerL E F hF s β c₁ c₂ hs hβ hc w hw
  obtain ⟨Ku, hKu, Pu, hupper⟩ := MixU.upper E F hF s c₁ c₂ hs hc
  obtain ⟨Km, Pm, hmixed⟩ := MixG.mixed E F hF s β c₁ c₂ hs hβ hc w hw
  obtain ⟨N8, hN8⟩ := MixL.U8_le s β c₁ c₂ hs hβ hc
  set C := max (max (1 / cL) (2 * Ku + 1)) (max Km 1)
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, by linarith, max (max PL Pu) (max Pm N8), fun p hpf hP j hj hsc U hU => ?_⟩
  have hpp := hpf.out
  have hpL : PL ≤ p := le_trans (by simp) hP
  have hpu : Pu ≤ p := le_trans (by simp) hP
  have hpm : Pm ≤ p := le_trans (by simp) hP
  have hp8 : N8 ≤ p := le_trans (by simp) hP
  have hx1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
  have hYZ : Ypar p β ≤ Zpar p β := Real.exp_le_exp.mpr
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hY1 : 1 ≤ Real.log (Ypar p β) := by
    simp only [Ypar, Real.log_exp]; exact Real.one_le_rpow hx1 (by linarith)
  have hUr : Ypar p β ≤ U ∧ U ≤ Zpar p β := by
    rcases hU with rfl | rfl
    · exact ⟨le_rfl, hYZ⟩
    · exact ⟨hYZ, le_rfl⟩
  have hU0 : 0 < U := lt_of_lt_of_le (Real.exp_pos _) hUr.1
  have hlogU : 1 ≤ Real.log U := hY1.trans (Real.log_le_log (Real.exp_pos _) hUr.1)
  have hU2 : 2 ≤ U := by
    have := Real.add_one_le_exp (Real.log U)
    rw [Real.exp_log hU0] at this; linarith
  intro m2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h1 := hlow p hpL j hj hsc U hUr.1 hUr.2
    have h2 : 1 / C ≤ cL := by
      rw [div_le_iff₀ (by linarith)]
      have : 1 / cL ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
      rw [div_le_iff₀ hcL] at this; linarith
    calc Real.log U / C = (1 / C) * Real.log U := by ring
      _ ≤ cL * Real.log U := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ m2 := h1
  · have h8 := hN8 p hp8 j hj hsc U hU0 hUr.2
    have hup := hupper p hpu j hj hsc 1 U le_rfl (by linarith) h8 (idx p U) (fun n hn => by
        obtain ⟨hn1, hpn⟩ := Finset.mem_filter.mp hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn1
        exact ⟨by exact_mod_cast h1, (Nat.cast_le.mpr h2).trans (Nat.floor_le hU0.le), hpn⟩)
      (fun n => (w (n / U) : ℂ)) (fun n => by
        have := hw.2.1 (n / U) (by positivity)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
    have e : m2 = (∑ χ ∈ Xchars p j, ‖∑ n ∈ idx p U, lam F n / Real.sqrt n * (w (n / U) : ℂ) *
        χ (n : ZMod (p ^ j))‖ ^ 2) / (Xchars p j).card := rfl
    rw [e]
    refine hup.trans ?_
    rw [div_one]
    have : 2 * Ku + 1 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    nlinarith
  · exact (hmixed p hpm j hj hsc U hU2 hUr.2).trans (le_trans (le_max_left _ _) (le_max_right _ _))

open Lemma2Aux AsymAux ComplexConjugate in
set_option maxHeartbeats 2000000 in
/-- **Lemma 2** (`lower`): under (gap), at an admissible scale with `M(q) ≤ C₀ log q`,
`J ≫ p³ (log Z)⁴ / (log q)³`. -/
theorem lemma2_lower (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (D : ℕ) (hD : 0 < D)
    (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n)
    (s β c₁ c₂ C₀ : ℝ) (hs : 1 / 3 < s ∧ s < 1) (hβ : 0 < β ∧ β < s) (hc : 0 < c₁ ∧ c₁ ≤ c₂)
    (w : ℝ → ℝ) (hw : IsCutoff w) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → secondMoment F p j ≤ C₀ * Real.log ((p : ℝ) ^ j) →
        GapProperty E F D p j →
          c * (p : ℝ) ^ 3 * Real.log (Zpar p β) ^ 4 / Real.log ((p : ℝ) ^ j) ^ 3 ≤
            fourthMoment F w p j β := by
  obtain ⟨C, hC, P₁, hmix⟩ := mix E F hF s β c₁ c₂ hs hβ hc w hw
  set Ω := period E with hΩdef
  have hΩ : 0 < Ω := WeierstrassCurve.leastPositiveRealPeriod_neronLattice_pos E
  set C₀' := max C₀ 1
  have hC₀' : 0 < C₀' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨Ω ^ 2 / (2048 * C ^ 4 * (D : ℝ) ^ 2 * C₀' ^ 3), by positivity, ?_⟩
  obtain ⟨P₂, h2⟩ := ev_nat ((Filter.eventually_ge_atTop (3 : ℝ)).and
    (ev_rpow_ge (β / 2) (4 * C ^ 2 + 2) (by linarith [hβ.1])))
  refine ⟨max P₁ P₂, ?_⟩
  intro p _ hp j hj hsc hM hgap
  have hp1 : P₁ ≤ p := le_trans (le_max_left _ _) hp
  have hp2 : P₂ ≤ p := le_trans (le_max_right _ _) hp
  obtain ⟨hx3, ht⟩ := h2 p hp2
  have hpne2 : p ≠ 2 := by
    intro h; rw [h] at hx3; norm_num at hx3
  set x : ℝ := (p : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  set LZ := Real.log (Zpar p β) with hLZdef
  set LY := Real.log (Ypar p β) with hLYdef
  set Lq := Real.log ((p : ℝ) ^ j) with hLqdef
  have hLZ : LZ = x ^ β := log_Zpar p β
  have hLY : LY = x ^ (β / 2) := by simp only [hLYdef, Ypar, Real.log_exp, hxdef]
  have hLq : 0 < Lq := lt_of_lt_of_le (mul_pos hc.1 (by positivity)) hsc.1
  -- `mix` at `Z` and `Y`
  have hmZ := hmix p hp1 j hj hsc (Zpar p β) (by simp)
  have hmY := hmix p hp1 j hj hsc (Ypar p β) (by simp)
  dsimp only at hmZ hmY
  set XZ := (∑ χ ∈ Xchars p j, twistedL F χ * conj (PU F w p χ (Zpar p β))) / (Xchars p j).card
  set XY := (∑ χ ∈ Xchars p j, twistedL F χ * conj (PU F w p χ (Ypar p β))) / (Xchars p j).card
  set mZ := (∑ χ ∈ Xchars p j, ‖PU F w p χ (Zpar p β)‖ ^ 2) / (Xchars p j).card
  set mY := (∑ χ ∈ Xchars p j, ‖PU F w p χ (Ypar p β)‖ ^ 2) / (Xchars p j).card
  obtain ⟨⟨hmZlo, -⟩, hXZ⟩ := hmZ
  obtain ⟨⟨-, hmYhi⟩, hXY⟩ := hmY
  -- `‖XZ - XY‖ ≥ log Z / (2C)`
  have hasym : C * LY + 2 * C ≤ LZ / (2 * C) := by
    rw [hLZ, hLY]
    set t := x ^ (β / 2)
    have htt : x ^ β = t * t := by rw [← Real.rpow_add hx0]; ring_nf
    rw [htt, le_div_iff₀ (by positivity)]
    have ht2 : 2 ≤ t := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ t by linarith)]
  have hdiff : LZ / (2 * C) ≤ ‖XZ - XY‖ := by
    have e : (((mZ - mY : ℝ)) : ℂ) = (XZ - XY) - (XZ - mZ) + (XY - mY) := by push_cast; ring
    have h1 : |mZ - mY| ≤ ‖XZ - XY‖ + C + C := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
      calc ‖(XZ - XY) - (XZ - (mZ : ℂ)) + (XY - mY)‖
          ≤ ‖(XZ - XY) - (XZ - (mZ : ℂ))‖ + ‖XY - (mY : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖XZ - XY‖ + ‖XZ - (mZ : ℂ)‖ + ‖XY - (mY : ℂ)‖ := by
          gcongr; exact norm_sub_le _ _
        _ ≤ ‖XZ - XY‖ + C + C := by gcongr
    have h2 := le_abs_self (mZ - mY)
    have h3 : LZ / C - LZ / (2 * C) = LZ / (2 * C) := by field_simp; ring
    linarith
  -- the correlation with `T = T_Z - T_Y`
  set T : ZMod (p ^ j) → ℂ := fun a => TU F w p j (Zpar p β) a - TU F w p j (Ypar p β) a
  have hcorr : (∑ a : (ZMod (p ^ j))ˣ, (Scirc E F p j a : ℂ) * conj (T a)) /
      Fintype.card (ZMod (p ^ j))ˣ = ((p : ℂ) - 1) / (Ω : ℂ) * (XZ - XY) := by
    have hZ := corr_identity E F hF p hpne2 j hj w (Zpar p β)
    have hY := corr_identity E F hF p hpne2 j hj w (Ypar p β)
    simp only [T, map_sub, mul_sub, Finset.sum_sub_distrib, sub_div, hZ, hY]
    ring
  have hpp := (Fact.out : p.Prime)
  have hx1 : 1 < x := by linarith
  set G : ℝ := (Fintype.card (ZMod (p ^ j))ˣ : ℝ) with hGdef
  have hG : G = x ^ (j - 1) * (x - 1) := by
    rw [hGdef, ZMod.card_units_eq_totient, Nat.totient_prime_pow hpp (by omega)]
    push_cast [Nat.cast_sub hpp.one_le]; ring
  have hGpos : 0 < G := by rw [hG]; exact mul_pos (by positivity) (by linarith)
  set f : (ZMod (p ^ j))ˣ → ℝ := fun a => |Scirc E F p j a|
  set g : (ZMod (p ^ j))ˣ → ℝ := fun a => ‖T (a : ZMod (p ^ j))‖
  set a := (x - 1) * LZ / (2 * C * Ω) with hadef
  have hLZ0 : 0 ≤ LZ := by rw [hLZ]; positivity
  have ha0 : 0 ≤ a := by rw [hadef]; exact div_nonneg (mul_nonneg (by linarith) hLZ0) (by positivity)
  -- `a ≤ 𝔼 f g`
  have hfg : a ≤ (∑ i, f i * g i) / G := by
    have hn := congrArg norm hcorr
    rw [norm_div, norm_mul] at hn
    have e1 : ‖((p : ℂ) - 1) / (Ω : ℂ)‖ = (x - 1) / Ω := by
      rw [show ((p : ℂ) - 1) / (Ω : ℂ) = (((x - 1) / Ω : ℝ) : ℂ) by rw [hxdef]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hΩ)]
    have e2 : ‖((Fintype.card (ZMod (p ^ j))ˣ : ℕ) : ℂ)‖ = G := by
      rw [Complex.norm_natCast]
    rw [e1, e2] at hn
    have hle : ‖∑ i, (Scirc E F p j i : ℂ) * conj (T i)‖ ≤ ∑ i, f i * g i := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have h3 : a ≤ (x - 1) / Ω * ‖XZ - XY‖ := by
      calc a = (x - 1) / Ω * (LZ / (2 * C)) := by rw [hadef]; field_simp
        _ ≤ (x - 1) / Ω * ‖XZ - XY‖ :=
          mul_le_mul_of_nonneg_left hdiff (div_nonneg (by linarith) hΩ.le)
    rw [← hn] at h3
    exact h3.trans (div_le_div_of_nonneg_right hle hGpos.le)
  -- Hölder for averages
  have hH := holder_four Finset.univ f g (fun i => abs_nonneg _) (fun i => norm_nonneg _)
  set Ef := (∑ i, f i) / G
  set Ef2 := (∑ i, f i ^ 2) / G
  set Eg4 := (∑ i, g i ^ 4) / G
  have hHavg : ((∑ i, f i * g i) / G) ^ 4 ≤ Ef ^ 2 * Ef2 * Eg4 := by
    have e : Ef ^ 2 * Ef2 * Eg4 = ((∑ i, f i) ^ 2 * (∑ i, f i ^ 2) * ∑ i, g i ^ 4) / G ^ 4 := by
      simp only [Ef, Ef2, Eg4]
      field_simp
    rw [e, div_pow]
    exact div_le_div_of_nonneg_right hH (by positivity)
  -- spacing and the second moment
  have hsp : Ef ≤ 2 * D / x * Ef2 := by
    have h := spacing E F D hD p j hj hgap
    have e1 : Ef2 = avgG p j (fun a => Scirc E F p j a ^ 2) := by
      simp only [Ef2, avgG, f, sq_abs, hGdef]
    rw [e1]; exact h
  set A := (x - 1) * C₀' * Lq / Ω ^ 2 with hAdef
  have hEf2 : Ef2 ≤ A := by
    have h := (fourier E F hF p hpne2 j hj).2.1
    have e1 : Ef2 = avgG p j (fun a => Scirc E F p j a ^ 2) := by
      simp only [Ef2, avgG, f, sq_abs, hGdef]
    rw [e1, h, hAdef]
    have hM' : secondMoment F p j ≤ C₀' * Lq :=
      hM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLq.le)
    have : ((p : ℝ) - 1) / Ω ^ 2 * secondMoment F p j ≤ ((p : ℝ) - 1) / Ω ^ 2 * (C₀' * Lq) :=
      mul_le_mul_of_nonneg_left hM' (div_nonneg (by linarith) (by positivity))
    calc ((p : ℝ) - 1) / Ω ^ 2 * secondMoment F p j ≤ ((p : ℝ) - 1) / Ω ^ 2 * (C₀' * Lq) := this
      _ = (x - 1) * C₀' * Lq / Ω ^ 2 := by rw [hxdef]; ring
  -- the fourth moment over units
  set J := fourthMoment F w p j β with hJdef
  have hJ0 : 0 ≤ J := by rw [hJdef, fourthMoment]; positivity
  have hEg4 : Eg4 ≤ 2 * J := by
    have h1 : ∑ i, g i ^ 4 ≤ ∑ y : ZMod (p ^ j), ‖T y‖ ^ 4 :=
      units_fourth_le (fun y => ‖T y‖ ^ 4) (fun y => by positivity)
    have h2 : ∑ y : ZMod (p ^ j), ‖T y‖ ^ 4 = x ^ j * J := by
      have hJe : J = (∑ y : ZMod (p ^ j), ‖T y‖ ^ 4) / x ^ j := rfl
      rw [hJe]
      field_simp
    have h3 : x ^ j = x * x ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2, h3] at h1
    have h4 : Eg4 ≤ x * x ^ (j - 1) * J / G := div_le_div_of_nonneg_right h1 hGpos.le
    refine h4.trans ?_
    rw [div_le_iff₀ hGpos, hG]
    have hxj : 0 ≤ x ^ (j - 1) * J := by positivity
    nlinarith
  -- combine
  have hEf0 : 0 ≤ Ef := div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) hGpos.le
  have hEf20 : 0 ≤ Ef2 := div_nonneg (Finset.sum_nonneg fun i _ => by positivity) hGpos.le
  have hEg40 : 0 ≤ Eg4 := div_nonneg (Finset.sum_nonneg fun i _ => by positivity) hGpos.le
  have hA0 : 0 ≤ A := le_trans hEf20 hEf2
  have hEfA : Ef ≤ 2 * D / x * A := hsp.trans (mul_le_mul_of_nonneg_left hEf2 (by positivity))
  have key : a ^ 4 ≤ (2 * D / x * A) ^ 2 * A * (2 * J) := by
    calc a ^ 4 ≤ ((∑ i, f i * g i) / G) ^ 4 := pow_le_pow_left₀ ha0 hfg 4
      _ ≤ Ef ^ 2 * Ef2 * Eg4 := hHavg
      _ ≤ (2 * D / x * A) ^ 2 * A * (2 * J) := by
        apply mul_le_mul (mul_le_mul (pow_le_pow_left₀ hEf0 hEfA 2) hEf2 hEf20 (by positivity))
          hEg4 hEg40 (by positivity)
  -- clear denominators
  have hP : (x - 1) ^ 4 * LZ ^ 4 * x ^ 2 * Ω ^ 2 ≤
      128 * C ^ 4 * (D : ℝ) ^ 2 * (x - 1) ^ 3 * C₀' ^ 3 * Lq ^ 3 * J := by
    have h := mul_le_mul_of_nonneg_left key (show 0 ≤ 16 * C ^ 4 * Ω ^ 6 * x ^ 2 by positivity)
    have e1 : 16 * C ^ 4 * Ω ^ 6 * x ^ 2 * a ^ 4 = (x - 1) ^ 4 * LZ ^ 4 * x ^ 2 * Ω ^ 2 := by
      rw [hadef]; field_simp; ring
    have e2 : 16 * C ^ 4 * Ω ^ 6 * x ^ 2 * ((2 * D / x * A) ^ 2 * A * (2 * J)) =
        128 * C ^ 4 * (D : ℝ) ^ 2 * (x - 1) ^ 3 * C₀' ^ 3 * Lq ^ 3 * J := by
      rw [hAdef]; field_simp; ring
    linarith
  have hP' : (x - 1) * LZ ^ 4 * x ^ 2 * Ω ^ 2 ≤ 128 * C ^ 4 * (D : ℝ) ^ 2 * C₀' ^ 3 * Lq ^ 3 * J := by
    have hx13 : 0 < (x - 1) ^ 3 := by have : 0 < x - 1 := by linarith
                                      positivity
    refine le_of_mul_le_mul_right ?_ hx13
    calc (x - 1) * LZ ^ 4 * x ^ 2 * Ω ^ 2 * (x - 1) ^ 3 = (x - 1) ^ 4 * LZ ^ 4 * x ^ 2 * Ω ^ 2 := by ring
      _ ≤ _ := hP
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity)]
  have hx16 : x ≤ 16 * (x - 1) := by linarith
  have hfin : x ^ 3 * LZ ^ 4 * Ω ^ 2 ≤ 16 * ((x - 1) * LZ ^ 4 * x ^ 2 * Ω ^ 2) := by
    have : 0 ≤ LZ ^ 4 * x ^ 2 * Ω ^ 2 := by positivity
    nlinarith
  have e3 : Ω ^ 2 / (2048 * C ^ 4 * (D : ℝ) ^ 2 * C₀' ^ 3) * x ^ 3 * LZ ^ 4 =
      x ^ 3 * LZ ^ 4 * Ω ^ 2 / (2048 * C ^ 4 * (D : ℝ) ^ 2 * C₀' ^ 3) := by ring
  rw [e3, div_le_iff₀ (by positivity)]
  nlinarith

open Up4A Up4B Up4C Up4D AsymAux in
set_option maxHeartbeats 4000000 in
/-- **Lemma 4** (`up4`): for every `ε > 0`, `J ≪_ε (p^{2+ε} + p R₀³)(log Z)²`. -/
theorem lemma4_up4 (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (s β c₁ c₂ ε : ℝ) (hs : 1 / 3 < s ∧ s < 1)
    (hβ : 0 < β ∧ β < s) (hc : 0 < c₁ ∧ c₁ ≤ c₂) (hε : 0 < ε) (w : ℝ → ℝ) (hw : IsCutoff w) :
    ∃ C : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j →
        fourthMoment F w p j β ≤
          C * ((p : ℝ) ^ (2 + ε) + p * (R0 p j β : ℝ) ^ 3) * Real.log (Zpar p β) ^ 2 := by
  set B : ℝ := 2000 with hBdef
  have hB0 : (0 : ℝ) < B := by norm_num
  -- the inputs
  obtain ⟨Cind, Pind, hind⟩ := individual E F hF s β c₁ c₂ hs hβ hc w hw
  obtain ⟨C3, P3, h3⟩ := lemma3_span s c₁ c₂ B (ε / 2) hs hc hB0 (by positivity)
  obtain ⟨CRB, PRB, hRB⟩ := card_RB_le B s c₁ c₂ hs hc hB0
  obtain ⟨C₁, hC₁, hlam⟩ := lam_bound F hF
  obtain ⟨Cd, hCd, hdiv⟩ := TauCeti.exists_pos_card_divisors_pow_le_rpow 2
    (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨Clc0, hLC0⟩ := lattice_count
  set Clc := max Clc0 0
  have hClc : 0 ≤ Clc := le_max_right _ _
  have hLC : ∀ Λ : AddSubgroup (ℤ × ℤ), Λ.FiniteIndex → ∀ y₁ y₂ U₁ U₂ : ℝ,
      0 ≤ U₁ → 0 ≤ U₂ → ((∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
        |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) →
          (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ Clc * (U₁ * U₂ / Λ.index)) := by
    intro Λ hΛ y₁ y₂ U₁ U₂ hU₁ hU₂ hex
    refine ((hLC0 Λ hΛ y₁ y₂ U₁ U₂ hU₁ hU₂).2 hex).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  set Ccc := C₁ * Cd
  have hCcc : 0 ≤ Ccc := mul_nonneg hC₁ hCd.le
  obtain ⟨Nrest, hrest⟩ := rest_small β ⟨hβ.1, by linarith [hβ.2, hs.2]⟩ Ccc Clc C₁ hCcc hClc hC₁
  have hev := (Filter.eventually_ge_atTop (3 : ℝ)).and <|
    (ev_rpow_ge (s - β) (12 / c₁) (by linarith [hβ.2])).and <|
    (ev_rpow_ge s (4 * (Real.log 6 + 1) / c₁) (by linarith [hs.1])).and <|
    (ev_log_sq s (2 * (B + 1) / c₁) (by linarith [hs.1])).and <|
    (ev_log_sq (ε / 2) ((B + 1) ^ 2) (by positivity))
  obtain ⟨Nas, has⟩ := ev_nat hev
  set Cind' := max Cind 0
  set C3' := max C3 0
  set CRB' := max CRB 0
  have hCind' : 0 ≤ Cind' := le_max_right _ _
  have hC3' : 0 ≤ C3' := le_max_right _ _
  have hCRB' : 0 ≤ CRB' := le_max_right _ _
  refine ⟨4 / 3 * Cind' + 4 / 3 * C3' ^ 2 * Cind' + 352 * CRB' ^ 2 * Cind' + 4 / 3,
    max (max (max Pind P3) (max PRB Nrest)) Nas, ?_⟩
  intro p _ hp j hj hsc
  have hpind : Pind ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hp)
  have hp3 : P3 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hp)
  have hpRB : PRB ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hp)
  have hprest : Nrest ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hp)
  have hpas : Nas ≤ p := le_trans (le_max_right _ _) hp
  obtain ⟨hx3, hsb, hs6, hsl, heps⟩ := has p hpas
  set x : ℝ := (p : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hp2 : p ≠ 2 := by
    intro h; rw [hxdef, h] at hx3; norm_num at hx3
  set lg := Real.log x with hlgdef
  have hlg : 0 < lg := Real.log_pos hx1
  -- the scale
  have hc1 := hc.1
  have hc1' : c₁ ≠ 0 := hc.1.ne'
  have hjlg : c₁ * x ^ s ≤ j * lg := by rw [← Real.log_pow]; exact hsc.1
  have hjj : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by
    have : j ≤ 2 * (j - j / 2) := by omega
    exact_mod_cast this
  have hhalf : c₁ * x ^ s / 2 ≤ ((j - j / 2 : ℕ) : ℝ) * lg := by nlinarith
  have hxs : x ^ β * x ^ (s - β) = x ^ s := by rw [← Real.rpow_add hx0]; ring_nf
  have h3β : 3 * x ^ β ≤ c₁ * x ^ s / 4 := by
    have := mul_le_mul_of_nonneg_left hsb (show 0 ≤ c₁ * x ^ β / 4 by positivity)
    have e : c₁ * x ^ β / 4 * (12 / c₁) = 3 * x ^ β := by field_simp; ring
    rw [← hxs]; nlinarith
  have hlog6 : Real.log 6 + 1 ≤ c₁ * x ^ s / 4 := by
    rw [div_le_iff₀ hc.1, mul_comm] at hs6; linarith
  have hZ1 : 1 ≤ Zpar p β := Real.one_le_exp (by positivity)
  have hqj : (x : ℝ) ^ (j - j / 2) = Real.exp (((j - j / 2 : ℕ) : ℝ) * lg) := by
    rw [← Real.exp_log (pow_pos hx0 _), Real.log_pow]
  have hsize : 6 * Zpar p β ^ 3 < x ^ (j - j / 2) := by
    rw [hqj]
    have e : 6 * Zpar p β ^ 3 = Real.exp (Real.log 6 + 3 * x ^ β) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 6)]
      unfold Zpar
      rw [← Real.exp_nat_mul]; norm_num [hxdef]
    rw [e, Real.exp_lt_exp]
    linarith
  have hZ2 : Zpar p β ^ 2 < x ^ j := by
    calc Zpar p β ^ 2 ≤ 6 * Zpar p β ^ 3 := by nlinarith [pow_pos (lt_of_lt_of_le one_pos hZ1) 2]
      _ < x ^ (j - j / 2) := hsize
      _ ≤ x ^ j := pow_le_pow_right₀ hx1.le (Nat.sub_le _ _)
  have hBj : x ^ B < x ^ (j - j / 2) := by
    have h1 : (B + 1) * lg ≤ c₁ * x ^ s / 2 := by
      have hh := hsl
      rw [div_mul_eq_mul_div, div_le_iff₀ hc.1] at hh
      nlinarith [sq_nonneg lg]
    have h2 : B < ((j - j / 2 : ℕ) : ℝ) := by
      have : (B + 1) * lg ≤ ((j - j / 2 : ℕ) : ℝ) * lg := h1.trans hhalf
      have := le_of_mul_le_mul_right this hlg
      linarith
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hx1 h2
  have hBlog : (1 + B * lg) ^ 4 ≤ x ^ ε := by
    have h1 : 1 + B * lg ≤ (B + 1) * (1 + lg) := by nlinarith
    have h2 : (1 + B * lg) ^ 2 ≤ x ^ (ε / 2) := by
      calc (1 + B * lg) ^ 2 ≤ ((B + 1) * (1 + lg)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = (B + 1) ^ 2 * (1 + lg) ^ 2 := by ring
        _ ≤ x ^ (ε / 2) := heps
    calc (1 + B * lg) ^ 4 = ((1 + B * lg) ^ 2) ^ 2 := by ring
      _ ≤ (x ^ (ε / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = x ^ ε := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  -- the expansion and the reduction to tuples without close pairs
  have hΔ : ∀ η ∈ Ds p j, η ∈ Delta p j := fun η h => by simpa [Ds] using h
  have hindp := hind p hpind j hj hsc
  set LZ := Real.log (Zpar p β) with hLZdef
  have hLZ1 : 1 ≤ LZ := by rw [hLZdef, log_Zpar]; exact Real.one_le_rpow hx1.le hβ.1.le
  set K := Cind' * LZ ^ 2
  have hK0 : 0 ≤ K := by positivity
  have hind' : ∀ η ∈ Delta p j,
      (∑ a : ZMod (p ^ j), ‖∑ n ∈ idx p (Zpar p β),
          lam F n / Real.sqrt n * (w (n / Zpar p β) - w (n / Ypar p β)) *
            ZMod.stdAddChar (a * (η : ZMod (p ^ j)) * (n : ZMod (p ^ j)))‖ ^ 4) / (p ^ j : ℝ) ≤
        Cind' * LZ ^ 2 := fun η hη =>
    (hindp η hη).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hKF : ∀ η ∈ Ds p j, (∑ a : ZMod (p ^ j), ‖Fe F w p j β η a‖ ^ 4) / (p ^ j : ℝ) ≤ K :=
    fun η hη => hind' η (hΔ η hη)
  have hK : ∀ η ∈ T4 p j, ‖tt F w p j β η‖ ≤ K := fun η hη =>
    tt_le F w p j β Cind' hind' η fun k => hΔ _ (Fintype.mem_piFinset.mp hη k)
  set J := fourthMoment F w p j β
  have hJ := fourthMoment_eq F w p j β hF hp2 hβ.1 hw
  have hJS : (∑ a : ZMod (p ^ j), ‖∑ c ∈ Ds p j, Fe F w p j β c a‖ ^ 4) / (p ^ j : ℝ) = J := by
    simp only [J, fourthMoment]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [TU_sub_eq F w p j β hβ.1 hw a]
  have hred := reduce_NC p j B F w β hj K hK0 hK hKF J hJ hJS
  -- the three classes of tuples without close pairs
  set Er := ((Nat.log 2 ⌊Zpar p β⌋₊ + 1 : ℕ) : ℝ) ^ 4 *
    (Ccc ^ 4 * zeta98 * (Ypar p β / 2) ^ (-(3 / 8 : ℝ)) +
      (16 * Clc ^ 2 * C₁ ^ 16 * (1 + Real.log (2 * Zpar p β)) ^ 1020 / (p : ℝ) ^ B) ^ (1 / 4 : ℝ))
  have hEr0 : 0 ≤ Er := by
    have hz0 : 0 ≤ zeta98 := tsum_nonneg fun t => by positivity
    have : 0 < Ypar p β / 2 := by have := Ypar_pos p β; linarith
    have : 0 ≤ Real.log (2 * Zpar p β) := Real.log_nonneg (by linarith)
    positivity
  have hcc : ∀ n : ℕ, 1 ≤ n → ‖cc F w p β n‖ ≤ Ccc * (n : ℝ) ^ (-(3 / 8 : ℝ)) :=
    cc_rpow_bound F w hw p β C₁ Cd hC₁ hlam hdiv
  set SS : (Fin 4 → (ZMod (p ^ j))ˣ) → Prop := fun η =>
    η 2 * (η 0)⁻¹ ∈ SpanSet p j B (η 1 * (η 0)⁻¹) ∧ η 3 * (η 0)⁻¹ ∈ SpanSet p j B (η 1 * (η 0)⁻¹)
  have hpt : ∀ η ∈ (T4 p j).filter (NC p j B), ‖tt F w p j β η‖ ≤
      (if D3 p j β η then K else 0) + (if SS η then K else 0) + Er := by
    intro η hη
    obtain ⟨hT, hNC⟩ := Finset.mem_filter.mp hη
    have hηΔ : ∀ k, η k ∈ Delta p j := fun k => hΔ _ (Fintype.mem_piFinset.mp hT k)
    by_cases hD3 : D3 p j β η
    · rw [if_pos hD3]
      have := hK η hT
      split_ifs <;> linarith
    rw [if_neg hD3, zero_add]
    by_cases hBad : Bad p j B β η
    · obtain ⟨⟨n, hn, m, hm, i0, l0, hdet⟩, r1, r2, hPB, hng⟩ := hBad
      have hnz := all_Dm_ne_zero p j B hPB hn hm hdet hZ2 hBj hNC hng
      have hsm := all_Dm_small p B hng hnz
      have hSS : SS η := ⟨bad_rep p j B hPB hηΔ hnz hsm 2 3 (Or.inl ⟨rfl, rfl⟩),
        bad_rep p j B hPB hηΔ hnz hsm 3 2 (Or.inr ⟨rfl, rfl⟩)⟩
      rw [if_pos hSS]
      linarith [hK η hT]
    · have := tuple_rest p j F w hw β hβ.1 B C₁ Clc Ccc hC₁ hClc hCcc hlam hcc hLC η hD3 hBad
      split_ifs <;> linarith
  -- counting
  have hsumNC : ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η‖ ≤
      (((T4 p j).filter (D3 p j β)).card : ℝ) * K + (((T4 p j).filter SS).card : ℝ) * K +
        ((T4 p j).card : ℝ) * Er := by
    calc ‖∑ η ∈ (T4 p j).filter (NC p j B), tt F w p j β η‖
        ≤ ∑ η ∈ (T4 p j).filter (NC p j B), ‖tt F w p j β η‖ := norm_sum_le _ _
      _ ≤ ∑ η ∈ (T4 p j).filter (NC p j B),
          ((if D3 p j β η then K else 0) + (if SS η then K else 0) + Er) := Finset.sum_le_sum hpt
      _ ≤ ∑ η ∈ T4 p j, ((if D3 p j β η then K else 0) + (if SS η then K else 0) + Er) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun η _ _ => by split_ifs <;> positivity)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
            ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  have hD3c := D3_count p j β hj hsize
  set Cs := C3' * x ^ (ε / 2)
  have hCs : 0 ≤ Cs := by positivity
  have hS : ∀ y ∈ Delta p j, ((SpanSet p j B y).card : ℝ) ≤ Cs := by
    intro y hy
    refine (h3 p hp3 j hj hsc y hy).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hSSc := bad_count p j B Cs hCs hj hS
  have hT4c : ((T4 p j).card : ℝ) ≤ x ^ 4 := by
    rw [T4, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [card_Ds p j (by omega)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hrest' : x ^ 4 * Er ≤ 1 := hrest p hprest
  have hRBc := hRB p hpRB j hj hsc
  have hRB2 : ((RB p j B).card : ℝ) ^ 2 ≤ CRB' ^ 2 * x ^ ε := by
    have h1 : ((RB p j B).card : ℝ) ≤ CRB' * (1 + B * lg) ^ 2 :=
      hRBc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ((RB p j B).card : ℝ) ^ 2 ≤ (CRB' * (1 + B * lg) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = CRB' ^ 2 * (1 + B * lg) ^ 4 := by ring
      _ ≤ CRB' ^ 2 * x ^ ε := mul_le_mul_of_nonneg_left hBlog (by positivity)
  -- the final inequality
  have hp1 : (p : ℝ) - 1 ≤ x := by linarith
  have hp10 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hx2ε : x ^ 2 * x ^ ε = x ^ (2 + ε) := by
    rw [Real.rpow_add hx0, show x ^ (2 : ℝ) = x ^ 2 by exact_mod_cast Real.rpow_natCast x 2]
  have hR03 : (0 : ℝ) ≤ (R0 p j β : ℝ) ^ 3 := by positivity
  have hX1 : 1 ≤ x ^ (2 + ε) * LZ ^ 2 := by
    have : 1 ≤ x ^ (2 + ε) := Real.one_le_rpow hx1.le (by linarith)
    nlinarith [one_le_pow₀ (n := 2) hLZ1]
  have T1 : (((T4 p j).filter (D3 p j β)).card : ℝ) * K ≤ Cind' * (x * (R0 p j β : ℝ) ^ 3 * LZ ^ 2) := by
    calc (((T4 p j).filter (D3 p j β)).card : ℝ) * K ≤ (((p : ℝ) - 1) * (R0 p j β : ℝ) ^ 3) * K :=
          mul_le_mul_of_nonneg_right hD3c hK0
      _ ≤ (x * (R0 p j β : ℝ) ^ 3) * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp1 hR03) hK0
      _ = _ := by ring
  have T2 : (((T4 p j).filter SS).card : ℝ) * K ≤ C3' ^ 2 * Cind' * (x ^ (2 + ε) * LZ ^ 2) := by
    calc (((T4 p j).filter SS).card : ℝ) * K ≤ (((p : ℝ) - 1) ^ 2 * Cs ^ 2) * K :=
          mul_le_mul_of_nonneg_right hSSc hK0
      _ ≤ (x ^ 2 * Cs ^ 2) * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hp10 hp1 2) (by positivity)) hK0
      _ = C3' ^ 2 * Cind' * ((x ^ 2 * (x ^ (ε / 2)) ^ 2) * LZ ^ 2) := by ring
      _ = C3' ^ 2 * Cind' * (x ^ (2 + ε) * LZ ^ 2) := by
          rw [← hx2ε, ← Real.rpow_natCast (x ^ (ε / 2)), ← Real.rpow_mul hx0.le]; norm_num
  have T3 : ((p : ℝ) - 1) ^ 2 * ((RB p j B).card : ℝ) ^ 2 * K ≤
      CRB' ^ 2 * Cind' * (x ^ (2 + ε) * LZ ^ 2) := by
    calc ((p : ℝ) - 1) ^ 2 * ((RB p j B).card : ℝ) ^ 2 * K ≤ x ^ 2 * (CRB' ^ 2 * x ^ ε) * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hp10 hp1 2) hRB2
            (by positivity) (by positivity)) hK0
      _ = CRB' ^ 2 * Cind' * ((x ^ 2 * x ^ ε) * LZ ^ 2) := by ring
      _ = _ := by rw [hx2ε]
  have T4' : ((T4 p j).card : ℝ) * Er ≤ 1 :=
    (mul_le_mul_of_nonneg_right hT4c hEr0).trans hrest'
  have hfinal : J ≤ 4 / 3 * (Cind' * (x * (R0 p j β : ℝ) ^ 3 * LZ ^ 2) +
      C3' ^ 2 * Cind' * (x ^ (2 + ε) * LZ ^ 2) + 1) +
        352 * (CRB' ^ 2 * Cind' * (x ^ (2 + ε) * LZ ^ 2)) := by
    have := hred
    have h352 : 352 * ((p : ℝ) - 1) ^ 2 * ((RB p j B).card : ℝ) ^ 2 * K ≤
        352 * (CRB' ^ 2 * Cind' * (x ^ (2 + ε) * LZ ^ 2)) := by linarith [T3]
    linarith [hsumNC, T1, T2, T4']
  calc J ≤ _ := hfinal
    _ ≤ (4 / 3 * Cind' + 4 / 3 * C3' ^ 2 * Cind' + 352 * CRB' ^ 2 * Cind' + 4 / 3) *
          (x ^ (2 + ε) + x * (R0 p j β : ℝ) ^ 3) * LZ ^ 2 := by
        have e : (4 / 3 * Cind' + 4 / 3 * C3' ^ 2 * Cind' + 352 * CRB' ^ 2 * Cind' + 4 / 3) *
            (x ^ (2 + ε) + x * (R0 p j β : ℝ) ^ 3) * LZ ^ 2 =
            4 / 3 * (Cind' * (x * (R0 p j β : ℝ) ^ 3 * LZ ^ 2)) +
            4 / 3 * (C3' ^ 2 * Cind' * (x ^ (2 + ε) * LZ ^ 2)) +
            352 * (CRB' ^ 2 * Cind' * (x ^ (2 + ε) * LZ ^ 2)) +
            4 / 3 * (x ^ (2 + ε) * LZ ^ 2) +
            (4 / 3 * Cind' * (x ^ (2 + ε) * LZ ^ 2) +
              (4 / 3 * C3' ^ 2 * Cind' + 352 * CRB' ^ 2 * Cind' + 4 / 3) *
                (x * (R0 p j β : ℝ) ^ 3 * LZ ^ 2)) := by ring
        rw [e]
        have hpos1 : 0 ≤ 4 / 3 * Cind' * (x ^ (2 + ε) * LZ ^ 2) := by positivity
        have hpos2 : 0 ≤ (4 / 3 * C3' ^ 2 * Cind' + 352 * CRB' ^ 2 * Cind' + 4 / 3) *
            (x * (R0 p j β : ℝ) ^ 3 * LZ ^ 2) := by positivity
        linarith

/-! ## Lemma 1: assembly and short blocks -/

open scoped ComplexConjugate

namespace L1A

/-- the smooth cutoff `ψ`: `1` on `(-∞, 1]`, `0` on `[4/3, ∞)` -/
noncomputable def psiC (x : ℝ) : ℝ := Real.smoothTransition (4 - 3 * x)

/-- the dyadic bump `Φ(x) = ψ(3x/4) - ψ(x)`, supported in `[1, 16/9]` -/
noncomputable def PhiC (x : ℝ) : ℝ := psiC (3 * x / 4) - psiC x

lemma psiC_nonneg (x : ℝ) : 0 ≤ psiC x := Real.smoothTransition.nonneg _
lemma psiC_le_one (x : ℝ) : psiC x ≤ 1 := Real.smoothTransition.le_one _
lemma psiC_eq_one {x : ℝ} (hx : x ≤ 1) : psiC x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma psiC_eq_zero {x : ℝ} (hx : 4 / 3 ≤ x) : psiC x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- the short-range bound (Lemma 1, short blocks) -/
def ShortBound {M : ℕ} [NeZero M] (F : Newform M 2) (s c₁ c₂ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
    InScale s c₁ c₂ p j → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n ∧ w n ≤ 1) →
      (∀ n : ℕ, (p : ℝ) ^ j / (p : ℝ) ^ 40 < n → w n = 0) →
      (∑ χ ∈ Xchars p j, ‖∑' n : ℕ, lam F n / Real.sqrt n * (w n : ℂ) * χ n‖ ^ 2) /
        (Xchars p j).card ≤ C * Real.log ((p : ℝ) ^ j)

/-- the long-block bound (Lemma 1, long blocks) -/
def LongBound {M : ℕ} [NeZero M] (F : Newform M 2) (s c₁ c₂ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
    InScale s c₁ c₂ p j → ∀ 𝒜 : Finset (ZMod (p ^ j))ˣ, 𝒜.Nonempty →
      (∀ ξ ∈ 𝒜, ξ ∈ Delta p j ∧ HasRepOfHeight p j ξ (((p : ℝ) ^ j) ^ (1 / 100 : ℝ))) →
      ∀ U : ℝ, (p : ℝ) ^ j / (p : ℝ) ^ 41 ≤ U → U ≤ 2 * (p : ℝ) ^ j * (p : ℝ) ^ 2 →
      (∑ χ ∈ Xchars p j, ‖∑' n : ℕ, lam F n / Real.sqrt n *
          ((Real.exp (-2 * Real.pi * n / (Real.sqrt M * (p : ℝ) ^ j)) * PhiC (n / U) : ℝ) : ℂ) *
            χ n‖ ^ 2) / (Xchars p j).card ≤ C * (p / 𝒜.card + 1)


/-- the second moment is at most four times the mean square of `A(√N q, χ)` -/
lemma sm_le_four (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (hF : E.IsNewformOf F) (p : ℕ) [hpf : Fact p.Prime] (hp : p ≠ 2) (hpM : ¬ p ∣ M)
    (j : ℕ) (hj : 2 ≤ j) :
    secondMoment F p j ≤ 4 * ((∑ χ ∈ Xchars p j,
      ‖Asum F χ (Real.sqrt M * (p : ℝ) ^ j)‖ ^ 2) / (Xchars p j).card) := by
  obtain ⟨w, hw, hafe⟩ := afe E F hF
  have hpp := hpf.out
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  have hcop : Nat.Coprime (p ^ j) M :=
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpM)
  set C₀ := Real.sqrt M * (p : ℝ) ^ j
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hC₀ : 0 < C₀ := by have := hpp.pos; positivity
  have hX : (M : ℝ) * ((p ^ j : ℕ) : ℝ) ^ 2 / C₀ = C₀ := by
    simp only [C₀]; push_cast
    have hs : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0.le
    have : (0 : ℝ) < (p : ℝ) ^ j := by have := hpp.pos; positivity
    field_simp
    nlinarith [hs]
  set X := Xchars p j
  have hmem : ∀ χ ∈ X, χ.IsPrimitive ∧ ∀ η ∈ Delta p j, χ (η : ZMod (p ^ j)) = 1 :=
    fun χ hχ => by simpa [X, Xchars] using hχ
  -- pointwise
  have hpt : ∀ χ ∈ X, ‖twistedL F χ‖ ^ 2 ≤
      2 * ‖Asum F χ C₀‖ ^ 2 + 2 * ‖Asum F χ⁻¹ C₀‖ ^ 2 := by
    intro χ hχ
    have h := hafe (p ^ j) hcop χ (hmem χ hχ).1 C₀ hC₀
    rw [hX] at h
    have hκ : ‖w * χ (M : ZMod (p ^ j)) * tau χ ^ 2 / ((p ^ j : ℕ) : ℂ)‖ = 1 := by
      have hu : IsUnit (M : ZMod (p ^ j)) := by
        rw [ZMod.isUnit_iff_coprime]; exact hcop.symm
      have h1 : ‖χ (M : ZMod (p ^ j))‖ = 1 := by
        have := χ.unit_norm_eq_one hu.unit; rwa [IsUnit.unit_spec] at this
      have h2 : ‖tau χ‖ = Real.sqrt ((p ^ j : ℕ) : ℝ) := by
        unfold tau; exact DirichletCharacter.norm_gaussSum_stdAddChar (hmem χ hχ).1
      have hw1 : ‖w‖ = 1 := by rcases hw with h | h <;> simp [h]
      rw [norm_div, norm_mul, norm_mul, norm_pow, hw1, h1, h2, Complex.norm_natCast,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      have : (0 : ℝ) < ((p ^ j : ℕ) : ℝ) := by exact_mod_cast pow_pos hpp.pos j
      field_simp
    rw [h]
    have := norm_add_le (Asum F χ C₀) (w * χ (M : ZMod (p ^ j)) * tau χ ^ 2 / ((p ^ j : ℕ) : ℂ) *
      Asum F χ⁻¹ C₀)
    rw [norm_mul, hκ, one_mul] at this
    nlinarith [norm_nonneg (Asum F χ C₀), norm_nonneg (Asum F χ⁻¹ C₀),
      norm_nonneg (Asum F χ C₀ + w * χ (M : ZMod (p ^ j)) * tau χ ^ 2 / ((p ^ j : ℕ) : ℂ) *
        Asum F χ⁻¹ C₀), sq_nonneg (‖Asum F χ C₀‖ - ‖Asum F χ⁻¹ C₀‖)]
  -- the inverse permutes `𝒳`
  have hinv : ∑ χ ∈ X, ‖Asum F χ⁻¹ C₀‖ ^ 2 = ∑ χ ∈ X, ‖Asum F χ C₀‖ ^ 2 := by
    refine Finset.sum_bij (fun χ _ => χ⁻¹) (fun χ hχ => ?_) (fun a _ b _ h => inv_inj.mp h)
      (fun χ hχ => ⟨χ⁻¹, ?_, inv_inv χ⟩) (fun _ _ => rfl)
    · obtain ⟨h1, h2⟩ := hmem χ hχ
      simp only [X, Xchars, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      refine ⟨h1.inv, fun η hη => ?_⟩
      rw [MulChar.inv_apply_eq_inv', h2 η hη, inv_one] 
    · obtain ⟨h1, h2⟩ := hmem χ hχ
      simp only [X, Xchars, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      refine ⟨h1.inv, fun η hη => ?_⟩
      rw [MulChar.inv_apply_eq_inv', h2 η hη, inv_one]
  have hcard : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  unfold secondMoment
  rw [show (4 : ℝ) * ((∑ χ ∈ X, ‖Asum F χ C₀‖ ^ 2) / X.card) =
    (∑ χ ∈ X, (2 * ‖Asum F χ C₀‖ ^ 2 + 2 * ‖Asum F χ⁻¹ C₀‖ ^ 2)) / X.card by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hinv]; ring]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hcard


/-- the mean square of a sum of `K + 2` pieces -/
lemma ms_split {ι : Type*} (X : Finset ι) (a t : ι → ℂ) (b : ℕ → ι → ℂ) (K : ℕ) :
    ∑ χ ∈ X, ‖a χ + ∑ k ∈ Finset.range K, b k χ + t χ‖ ^ 2 ≤
      3 * (∑ χ ∈ X, ‖a χ‖ ^ 2 + K * ∑ k ∈ Finset.range K, ∑ χ ∈ X, ‖b k χ‖ ^ 2 +
        ∑ χ ∈ X, ‖t χ‖ ^ 2) := by
  have hpt : ∀ χ ∈ X, ‖a χ + ∑ k ∈ Finset.range K, b k χ + t χ‖ ^ 2 ≤
      3 * (‖a χ‖ ^ 2 + K * ∑ k ∈ Finset.range K, ‖b k χ‖ ^ 2 + ‖t χ‖ ^ 2) := by
    intro χ _
    have h1 : ‖∑ k ∈ Finset.range K, b k χ‖ ≤ ∑ k ∈ Finset.range K, ‖b k χ‖ := norm_sum_le _ _
    have h2 : (∑ k ∈ Finset.range K, ‖b k χ‖) ^ 2 ≤ K * ∑ k ∈ Finset.range K, ‖b k χ‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.range K) (f := fun k => ‖b k χ‖)
      simpa using this
    have h3 : ‖a χ + ∑ k ∈ Finset.range K, b k χ + t χ‖ ≤ ‖a χ‖ + ‖∑ k ∈ Finset.range K, b k χ‖ + ‖t χ‖ :=
      norm_add₃_le
    have h4 : ‖∑ k ∈ Finset.range K, b k χ‖ ^ 2 ≤ K * ∑ k ∈ Finset.range K, ‖b k χ‖ ^ 2 :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
    set x := ‖a χ‖; set y := ‖∑ k ∈ Finset.range K, b k χ‖; set z := ‖t χ‖
    have hx := norm_nonneg (a χ); have hz := norm_nonneg (t χ)
    have hy : 0 ≤ y := norm_nonneg _
    have : ‖a χ + ∑ k ∈ Finset.range K, b k χ + t χ‖ ^ 2 ≤ (x + y + z) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm]

/-- the smooth partition of unity -/
lemma partition (x V : ℝ) (hV : 0 < V) (K : ℕ) :
    psiC (x / V) + ∑ k ∈ Finset.range K, PhiC (x / (V * (4 / 3) ^ k)) +
      (1 - psiC (x / (V * (4 / 3) ^ K))) = 1 := by
  have e : ∀ k : ℕ, PhiC (x / (V * (4 / 3) ^ k)) =
      psiC (x / (V * (4 / 3) ^ (k + 1))) - psiC (x / (V * (4 / 3) ^ k)) := by
    intro k
    unfold PhiC
    congr 2
    rw [pow_succ]; field_simp
  rw [Finset.sum_congr rfl fun k _ => e k,
    Finset.sum_range_sub (fun k => psiC (x / (V * (4 / 3) ^ k))), pow_zero, mul_one]
  ring


/-- `A(C, χ)` with the weights `λ(n)/√n` -/
lemma asum_eq_lam {M : ℕ} [NeZero M] (F : Newform M 2) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (C : ℝ) :
    Asum F χ C = ∑' n : ℕ, lam F n / Real.sqrt n *
      ((Real.exp (-2 * Real.pi * n / C) * 1 : ℝ) : ℂ) * χ n := by
  unfold Asum
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lam]
  rw [mul_div_right_comm, MixE.coeff_div_eq F n hn]
  push_cast; ring

/-- splitting a weighted sum along the partition of unity -/
lemma tsum_split {M : ℕ} [NeZero M] (F : Newform M 2) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (e : ℕ → ℝ) (K₁ : ℝ)
    (hK₁ : ∀ n : ℕ, ‖lam F n / Real.sqrt n‖ ≤ K₁) (he : Summable e) (he0 : ∀ n, 0 ≤ e n)
    (V : ℝ) (hV : 0 < V) (K : ℕ) :
    ∑' n : ℕ, lam F n / Real.sqrt n * ((e n * 1 : ℝ) : ℂ) * χ n =
      ∑' n : ℕ, lam F n / Real.sqrt n * ((e n * psiC (n / V) : ℝ) : ℂ) * χ n +
      ∑ k ∈ Finset.range K, ∑' n : ℕ, lam F n / Real.sqrt n *
        ((e n * PhiC (n / (V * (4 / 3) ^ k)) : ℝ) : ℂ) * χ n +
      ∑' n : ℕ, lam F n / Real.sqrt n *
        ((e n * (1 - psiC (n / (V * (4 / 3) ^ K))) : ℝ) : ℂ) * χ n := by
  have hsum : ∀ w : ℕ → ℝ, (∀ n, |w n| ≤ 1) →
      Summable (fun n : ℕ => lam F n / Real.sqrt n * ((e n * w n : ℝ) : ℂ) * χ n) := by
    intro w hw
    refine Summable.of_norm_bounded (he.mul_left K₁) (fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (he0 n)]
    have h1 := hK₁ n
    have h2 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h3 := hw n
    have h4 := he0 n
    calc ‖lam F n / Real.sqrt n‖ * (e n * |w n|) * ‖χ (n : ZMod q)‖
        ≤ ‖lam F n / Real.sqrt n‖ * (e n * 1) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h4) (norm_nonneg _))
            h2 (norm_nonneg _) (by positivity)
      _ ≤ K₁ * (e n * 1) * 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) zero_le_one
      _ = K₁ * e n := by ring
  have hψ : ∀ x : ℝ, |psiC x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (psiC_nonneg x)]; exact psiC_le_one x
  have hΦ : ∀ x : ℝ, |PhiC x| ≤ 1 := fun x => by
    unfold PhiC
    have := psiC_nonneg (3 * x / 4); have := psiC_le_one (3 * x / 4)
    have := psiC_nonneg x; have := psiC_le_one x
    rw [abs_le]; constructor <;> linarith
  have h1ψ : ∀ x : ℝ, |1 - psiC x| ≤ 1 := fun x => by
    have := psiC_nonneg x; have := psiC_le_one x
    rw [abs_le]; constructor <;> linarith
  set f₁ : ℕ → ℂ := fun n => lam F n / Real.sqrt n * ((e n * psiC (n / V) : ℝ) : ℂ) * χ n
  set f₂ : ℕ → ℕ → ℂ := fun k n => lam F n / Real.sqrt n *
    ((e n * PhiC (n / (V * (4 / 3) ^ k)) : ℝ) : ℂ) * χ n
  set f₃ : ℕ → ℂ := fun n => lam F n / Real.sqrt n *
    ((e n * (1 - psiC (n / (V * (4 / 3) ^ K))) : ℝ) : ℂ) * χ n
  have s1 : Summable f₁ := hsum _ fun n => hψ _
  have s2 : ∀ k ∈ Finset.range K, Summable (f₂ k) := fun k _ => hsum _ fun n => hΦ _
  have s3 : Summable f₃ := hsum _ fun n => h1ψ _
  have s2' : Summable (fun n => ∑ k ∈ Finset.range K, f₂ k n) := summable_sum s2
  rw [← Summable.tsum_finsetSum s2, ← s1.tsum_add s2', ← (s1.add s2').tsum_add s3]
  refine tsum_congr fun n => ?_
  have hp := partition n V hV K
  simp only [f₁, f₂, f₃]
  have hp' : ((e n * 1 : ℝ) : ℂ) = ((e n * psiC (n / V) : ℝ) : ℂ) +
      ∑ k ∈ Finset.range K, ((e n * PhiC (n / (V * (4 / 3) ^ k)) : ℝ) : ℂ) +
      ((e n * (1 - psiC (n / (V * (4 / 3) ^ K))) : ℝ) : ℂ) := by
    have hr : e n * 1 = e n * psiC (n / V) +
        ∑ k ∈ Finset.range K, e n * PhiC (n / (V * (4 / 3) ^ k)) +
        e n * (1 - psiC (n / (V * (4 / 3) ^ K))) := by
      rw [← Finset.mul_sum]; linear_combination (-e n) * hp
    rw [hr]; push_cast; rfl
  rw [hp']
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]


/-- the tail beyond `q p²` is small -/
lemma tail_small (K₁ Mr c₂ s : ℝ) (hK₁ : 0 ≤ K₁) (hM : 1 ≤ Mr) (hc₂ : 0 ≤ c₂) (hs : s < 1) :
    ∃ P : ℕ, ∀ x : ℝ, (P : ℝ) ≤ x → ∀ q : ℝ, 1 ≤ q → Real.log q ≤ c₂ * x ^ s →
      K₁ * Real.exp (-(2 * Real.pi / (Real.sqrt Mr * q)) * (q * x ^ 2 - 1)) *
        (1 + 1 / (2 * Real.pi / (Real.sqrt Mr * q))) ≤ 1 := by
  set sM := Real.sqrt Mr
  have hsM : 1 ≤ sM := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM
  set L := Real.log (K₁ * (1 + sM) + 1)
  have hL0 : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have hpi := Real.pi_gt_three
  set x₀ := (L + c₂ + 2 * Real.pi / sM + 1) * sM / (2 * Real.pi) + 1
  refine ⟨⌈x₀⌉₊, fun x hx q hq hlq => ?_⟩
  have hx₀ : x₀ ≤ x := le_trans (Nat.le_ceil _) hx
  have hx1 : 1 ≤ x := by
    have : 1 ≤ x₀ := by
      have : 0 ≤ (L + c₂ + 2 * Real.pi / sM + 1) * sM / (2 * Real.pi) := by positivity
      linarith
    linarith
  have hq0 : 0 < q := by linarith
  -- the exponent
  have he1 : -(2 * Real.pi / (sM * q)) * (q * x ^ 2 - 1) ≤ -(2 * Real.pi / sM) * (x ^ 2 - 1) := by
    have h1 : (q * x ^ 2 - 1) / q ≥ x ^ 2 - 1 := by
      rw [ge_iff_le, le_div_iff₀ hq0]; nlinarith
    have h2 : 2 * Real.pi / (sM * q) * (q * x ^ 2 - 1) = 2 * Real.pi / sM * ((q * x ^ 2 - 1) / q) := by
      field_simp
    have h3 : 0 ≤ 2 * Real.pi / sM := by positivity
    nlinarith
  -- the factor
  have hf : 1 + 1 / (2 * Real.pi / (sM * q)) ≤ (1 + sM) * Real.exp (c₂ * x) := by
    rw [one_div_div]
    have h1 : sM * q / (2 * Real.pi) ≤ sM * q := div_le_self (by positivity) (by linarith)
    have h2 : q ≤ Real.exp (c₂ * x) := by
      have : Real.log q ≤ c₂ * x := by
        refine hlq.trans (mul_le_mul_of_nonneg_left ?_ hc₂)
        calc x ^ s ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hs.le
          _ = x := Real.rpow_one x
      calc q = Real.exp (Real.log q) := (Real.exp_log hq0).symm
        _ ≤ _ := Real.exp_le_exp.mpr this
    have h3 : 1 ≤ Real.exp (c₂ * x) := Real.one_le_exp (by positivity)
    nlinarith
  have hK : K₁ * (1 + sM) ≤ Real.exp L := by
    rw [Real.exp_log (by positivity)]; linarith
  calc K₁ * Real.exp (-(2 * Real.pi / (sM * q)) * (q * x ^ 2 - 1)) *
        (1 + 1 / (2 * Real.pi / (sM * q)))
      ≤ K₁ * Real.exp (-(2 * Real.pi / sM) * (x ^ 2 - 1)) * ((1 + sM) * Real.exp (c₂ * x)) := by
        gcongr
    _ = (K₁ * (1 + sM)) * Real.exp (-(2 * Real.pi / sM) * (x ^ 2 - 1) + c₂ * x) := by
        rw [Real.exp_add]; ring
    _ ≤ Real.exp L * Real.exp (-(2 * Real.pi / sM) * (x ^ 2 - 1) + c₂ * x) := by gcongr
    _ = Real.exp (L - (2 * Real.pi / sM) * (x ^ 2 - 1) + c₂ * x) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ 1 := by
        rw [Real.exp_le_one_iff]
        set a := 2 * Real.pi / sM
        have ha : 0 ≤ a := by positivity
        have h1 : a * x₀ = L + c₂ + 2 * a + 1 := by
          simp only [x₀, a]; field_simp; ring
        have h2 : a * x₀ * x ≤ a * x * x := by
          have := mul_le_mul_of_nonneg_left hx₀ ha
          exact mul_le_mul_of_nonneg_right this (by linarith)
        have h6 : a * x₀ * x = (L + c₂ + 2 * a + 1) * x := by rw [h1]
        have h4 : L ≤ L * x := by nlinarith
        have h5 : a ≤ a * x := by nlinarith
        have h7 : a * (x ^ 2 - 1) = a * x * x - a := by ring
        rw [h7]
        nlinarith


set_option maxHeartbeats 2000000 in
/-- **(amplify)** from the short-range and long-block bounds -/
theorem amplify_of (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (s c₁ c₂ : ℝ) (hs : 1 / 3 < s ∧ s < 1)
    (hc : 0 < c₁ ∧ c₁ ≤ c₂) (hSB : ShortBound F s c₁ c₂) (hLB : LongBound F s c₁ c₂) :
    ∃ C : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → ∀ 𝒜 : Finset (ZMod (p ^ j))ˣ, 𝒜.Nonempty →
        (∀ ξ ∈ 𝒜, ξ ∈ Delta p j ∧ HasRepOfHeight p j ξ (((p : ℝ) ^ j) ^ (1 / 100 : ℝ))) →
        secondMoment F p j ≤
          C * (Real.log ((p : ℝ) ^ j) + p / 𝒜.card * (1 + Real.log p) ^ 2) := by
  obtain ⟨CS, PS, hS⟩ := hSB
  obtain ⟨CL, PL, hL⟩ := hLB
  obtain ⟨Cd, hCd, hdiv⟩ := TauCeti.exists_pos_card_divisors_pow_le_rpow 1
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hK₁ : ∀ n : ℕ, ‖lam F n / Real.sqrt n‖ ≤ Cd := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lam]; exact hCd.le
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (Real.sqrt_pos.mpr hn0)]
    have h1 := deligne_bound F n hn
    have h2 := hdiv n (by omega)
    rw [pow_one] at h2
    rw [Real.sqrt_eq_rpow]
    linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  obtain ⟨PT, hPT⟩ := tail_small Cd M c₂ s hCd.le hM1 (by linarith) hs.2
  set CS' := max CS 0
  set CL' := max CL 0
  refine ⟨12 * (CS' + 1) + 12 * 80000 * CL', max (max PS PL) (max PT (M + 3)),
    fun p hpf hP j hj hsc 𝒜 h𝒜 hA => ?_⟩
  have hpp := hpf.out
  have hpS : PS ≤ p := le_trans (by simp) hP
  have hpL : PL ≤ p := le_trans (by simp) hP
  have hpT : PT ≤ p := le_trans (by simp) hP
  have hpM3 : M + 3 ≤ p := le_trans (by simp) hP
  have hp2 : p ≠ 2 := by omega
  have hpM : ¬ p ∣ M := fun h => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) h; omega
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  have hx3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hx0 : (0 : ℝ) < p := by linarith
  set q : ℝ := (p : ℝ) ^ j
  have hq0 : 0 < q := by positivity
  have hq1 : 1 ≤ q := one_le_pow₀ (by linarith)
  set C₀ := Real.sqrt M * q
  have hC₀ : 0 < C₀ := by positivity
  set V := q / (p : ℝ) ^ 41
  have hV : 0 < V := by positivity
  -- the number of blocks
  have hex : ∃ K : ℕ, (p : ℝ) ^ 43 ≤ (4 / 3 : ℝ) ^ K := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ 43) (by norm_num : (1 : ℝ) < 4 / 3)
    exact ⟨K, hK.le⟩
  set K := Nat.find hex
  have hKspec : (p : ℝ) ^ 43 ≤ (4 / 3 : ℝ) ^ K := Nat.find_spec hex
  have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at this ⊢; linarith
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hKle : (K : ℝ) ≤ 200 * (1 + Real.log p) := by
    have hw : (p : ℝ) ^ 43 ≤ (4 / 3 : ℝ) ^ ⌈200 * Real.log p⌉₊ := by
      rw [← Real.exp_log (show (0 : ℝ) < (p : ℝ) ^ 43 by positivity),
        ← Real.exp_log (show (0 : ℝ) < (4 / 3 : ℝ) ^ ⌈200 * Real.log p⌉₊ by positivity),
        Real.exp_le_exp, Real.log_pow, Real.log_pow]
      have h1 : 200 * Real.log p ≤ ⌈200 * Real.log p⌉₊ := Nat.le_ceil _
      push_cast
      nlinarith
    have h1 : K ≤ ⌈200 * Real.log p⌉₊ := Nat.find_min' hex hw
    have h2 : (⌈200 * Real.log p⌉₊ : ℝ) ≤ 200 * Real.log p + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have : (K : ℝ) ≤ ⌈200 * Real.log p⌉₊ := by exact_mod_cast h1
    linarith
  -- the blocks
  set U : ℕ → ℝ := fun k => V * (4 / 3 : ℝ) ^ k
  have hUlo : ∀ k, V ≤ U k := fun k => le_mul_of_one_le_right hV.le (one_le_pow₀ (by norm_num))
  have hUhi : ∀ k < K, U k ≤ 2 * q * (p : ℝ) ^ 2 := by
    intro k hk
    have h1 : (4 / 3 : ℝ) ^ k < (p : ℝ) ^ 43 := lt_of_not_ge (Nat.find_min hex hk)
    have h2 : V * (p : ℝ) ^ 43 = q * (p : ℝ) ^ 2 := by
      simp only [V]; field_simp
    have : U k ≤ V * (p : ℝ) ^ 43 := mul_le_mul_of_nonneg_left h1.le hV.le
    nlinarith [sq_nonneg (p : ℝ), hq0]
  have hUK : q * (p : ℝ) ^ 2 ≤ U K := by
    have h2 : V * (p : ℝ) ^ 43 = q * (p : ℝ) ^ 2 := by
      simp only [V]; field_simp
    rw [← h2]; exact mul_le_mul_of_nonneg_left hKspec hV.le
  -- the weights
  set e : ℕ → ℝ := fun n => Real.exp (-2 * Real.pi * n / C₀)
  have he0 : ∀ n, 0 ≤ e n := fun n => (Real.exp_pos _).le
  have he1 : ∀ n, e n ≤ 1 := fun n => Real.exp_le_one_iff.mpr (by
    have : 0 ≤ 2 * Real.pi * n / C₀ := by positivity
    simp only [neg_mul]; rw [neg_div]; linarith)
  have hes : Summable e := by
    have hr : Real.exp (-2 * Real.pi / C₀) < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < 2 * Real.pi / C₀ := by positivity
      rw [neg_mul, neg_div]; linarith)
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le hr).congr fun n => ?_
    simp only [e]; rw [← Real.exp_nat_mul]; ring_nf
  set X := Xchars p j
  have hcard : ((X.card : ℕ) : ℝ) = (p : ℝ) ^ (j - 2) * (p - 1) := by
    rw [(Xchars_facts p hp2 j hj).1]; push_cast [Nat.cast_sub hpp.one_le]; ring
  have hX0 : (0 : ℝ) < X.card := by
    rw [hcard]; have : (0 : ℝ) < p - 1 := by linarith
    positivity
  -- the pieces
  set Sf : DirichletCharacter ℂ (p ^ j) → ℂ := fun χ =>
    ∑' n : ℕ, lam F n / Real.sqrt n * ((e n * psiC (n / V) : ℝ) : ℂ) * χ n
  set Bf : ℕ → DirichletCharacter ℂ (p ^ j) → ℂ := fun k χ =>
    ∑' n : ℕ, lam F n / Real.sqrt n * ((e n * PhiC (n / (V * (4 / 3) ^ k)) : ℝ) : ℂ) * χ n
  set Tf : DirichletCharacter ℂ (p ^ j) → ℂ := fun χ =>
    ∑' n : ℕ, lam F n / Real.sqrt n * ((e n * (1 - psiC (n / (V * (4 / 3) ^ K))) : ℝ) : ℂ) * χ n
  have hAd : ∀ χ : DirichletCharacter ℂ (p ^ j),
      Asum F χ C₀ = Sf χ + ∑ k ∈ Finset.range K, Bf k χ + Tf χ := by
    intro χ
    rw [asum_eq_lam]
    exact tsum_split F χ e Cd hK₁ hes he0 V hV K
  -- step 1
  have h1 := sm_le_four E F hF p hp2 hpM j hj
  -- step 2
  have h2 := ms_split X Sf Tf Bf K
  simp only [← hAd] at h2
  -- the short part
  have hSb : (∑ χ ∈ X, ‖Sf χ‖ ^ 2) / X.card ≤ CS' * Real.log q := by
    refine (hS p hpS j hj hsc (fun n => e n * psiC (n / V)) (fun n => ⟨?_, ?_⟩) (fun n hn => ?_)).trans ?_
    · exact mul_nonneg (he0 n) (psiC_nonneg _)
    · exact mul_le_one₀ (he1 n) (psiC_nonneg _) (psiC_le_one _)
    · have : (4 / 3 : ℝ) ≤ n / V := by
        rw [le_div_iff₀ hV]
        have h3 : (4 / 3 : ℝ) * V ≤ q / (p : ℝ) ^ 40 := by
          have e : q / (p : ℝ) ^ 40 = V * p := by simp only [V]; field_simp
          rw [e]; nlinarith
        linarith
      simp only [psiC_eq_zero this, mul_zero]
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hq1)
  -- the long blocks
  have hBb : ∀ k ∈ Finset.range K, (∑ χ ∈ X, ‖Bf k χ‖ ^ 2) / X.card ≤ CL' * (p / 𝒜.card + 1) := by
    intro k hk
    have hkK : k < K := Finset.mem_range.mp hk
    have := hL p hpL j hj hsc 𝒜 h𝒜 hA (U k) (hUlo k) (hUhi k hkK)
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · rfl
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- the tail
  have hTb : (∑ χ ∈ X, ‖Tf χ‖ ^ 2) / X.card ≤ 1 := by
    set T₀ := ⌊U K⌋₊
    set t := 2 * Real.pi / C₀
    have ht : 0 < t := by positivity
    have hpt : ∀ χ ∈ X, ‖Tf χ‖ ≤ 1 := by
      intro χ _
      set g : ℕ → ℝ := fun n => if T₀ < n then Cd * Real.exp (-t * n) else 0
      have hbound : ∀ n : ℕ, ‖lam F n / Real.sqrt n *
          ((e n * (1 - psiC (n / (V * (4 / 3) ^ K))) : ℝ) : ℂ) * χ n‖ ≤ g n := by
        intro n
        simp only [g]
        split_ifs with hn
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hK₁ n
          have h2 : ‖χ (n : ZMod (p ^ j))‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
          have h3 : |e n * (1 - psiC (n / (V * (4 / 3) ^ K)))| ≤ Real.exp (-t * n) := by
            rw [abs_mul, abs_of_nonneg (he0 n)]
            have := psiC_nonneg (n / (V * (4 / 3) ^ K)); have := psiC_le_one (n / (V * (4 / 3) ^ K))
            have h4 : |1 - psiC (n / (V * (4 / 3) ^ K))| ≤ 1 := by rw [abs_le]; constructor <;> linarith
            have h5 : e n = Real.exp (-t * n) := by simp only [e, t]; ring_nf
            rw [h5]
            exact mul_le_of_le_one_right (Real.exp_pos _).le h4
          calc ‖lam F n / Real.sqrt n‖ * |e n * (1 - psiC (n / (V * (4 / 3) ^ K)))| *
                ‖χ (n : ZMod (p ^ j))‖ ≤ Cd * Real.exp (-t * n) * 1 :=
                mul_le_mul (mul_le_mul h1 h3 (abs_nonneg _) hCd.le) h2 (norm_nonneg _) (by positivity)
            _ = Cd * Real.exp (-t * n) := mul_one _
        · have hle : (n : ℝ) ≤ U K := by
            push Not at hn
            exact le_trans (by exact_mod_cast hn) (Nat.floor_le (by positivity))
          have : psiC (n / (V * (4 / 3) ^ K)) = 1 := psiC_eq_one (by
            rw [div_le_one (by positivity)]; exact hle)
          simp [this]
      have hgs : Summable g := by
        have hr : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        refine Summable.of_nonneg_of_le (fun n => by simp only [g]; split_ifs <;> positivity)
          (fun n => ?_) ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left Cd)
        simp only [g]
        split_ifs
        · rw [← Real.exp_nat_mul]; ring_nf; rfl
        · positivity
      have hsn : Summable (fun n : ℕ => ‖lam F n / Real.sqrt n *
          ((e n * (1 - psiC (n / (V * (4 / 3) ^ K))) : ℝ) : ℂ) * χ n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgs
      refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hbound hgs).trans ?_)
      have hgsum : ∑' n, g n ≤ Cd * (Real.exp (-t * T₀) * (1 + 1 / t)) := by
        refine Real.tsum_le_of_sum_range_le (fun n => by simp only [g]; split_ifs <;> positivity)
          fun N => ?_
        have : ∑ a ∈ Finset.range N, g a =
            Cd * ∑ a ∈ (Finset.range N).filter (fun a => T₀ < a), Real.exp (-t * a) := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [g]; split_ifs <;> simp
        rw [this]
        exact mul_le_mul_of_nonneg_left (MixE.geom_tail t ht T₀ N) hCd.le
      refine hgsum.trans ?_
      have hT₀ : q * (p : ℝ) ^ 2 - 1 ≤ T₀ := by
        have := Nat.lt_floor_add_one (U K)
        linarith
      have hmono : Cd * (Real.exp (-t * T₀) * (1 + 1 / t)) ≤
          Cd * Real.exp (-(2 * Real.pi / (Real.sqrt M * q)) * (q * (p : ℝ) ^ 2 - 1)) *
            (1 + 1 / (2 * Real.pi / (Real.sqrt M * q))) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hCd.le
        rw [Real.exp_le_exp]
        simp only [t, C₀]
        have : 0 ≤ 2 * Real.pi / (Real.sqrt M * q) := by positivity
        nlinarith
      refine hmono.trans (hPT p (by exact_mod_cast hpT) q hq1 ?_)
      exact hsc.2
    calc (∑ χ ∈ X, ‖Tf χ‖ ^ 2) / X.card ≤ (∑ χ ∈ X, (1 : ℝ)) / X.card := by
          gcongr with χ hχ
          have := hpt χ hχ
          nlinarith [norm_nonneg (Tf χ)]
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp
  -- combine
  have hm : (𝒜.card : ℝ) ≤ p := by
    have hsub : 𝒜 ⊆ (Delta p j : Set (ZMod (p ^ j))ˣ).toFinset := fun ξ hξ =>
      Set.mem_toFinset.mpr (hA ξ hξ).1
    have h1 := Finset.card_le_card hsub
    have h2 := card_Delta p j (by omega) (delta_reduction_bijective p 1 j le_rfl (by omega))
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at h1
    have h3 : Nat.card (Delta p j : Set (ZMod (p ^ j))ˣ) = Nat.card (Delta p j) := rfl
    rw [h3, h2] at h1
    have : 𝒜.card ≤ p := le_trans h1 (Nat.sub_le _ _)
    exact_mod_cast this
  have hm0 : (0 : ℝ) < 𝒜.card := by exact_mod_cast h𝒜.card_pos
  have hpm : (p : ℝ) / 𝒜.card + 1 ≤ 2 * (p / 𝒜.card) := by
    have : 1 ≤ (p : ℝ) / 𝒜.card := by rw [le_div_iff₀ hm0]; linarith
    linarith
  have hlogq : 1 ≤ Real.log q := by
    rw [Real.le_log_iff_exp_le hq0]
    have : (9 : ℝ) ≤ q := by
      calc (9 : ℝ) = 3 ^ 2 := by norm_num
        _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hx3 2
        _ ≤ q := pow_le_pow_right₀ (by linarith) hj
    have := Real.exp_one_lt_d9
    linarith
  have hCS : 0 ≤ CS' := le_max_right _ _
  have hCL : 0 ≤ CL' := le_max_right _ _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hAvg : (∑ χ ∈ X, ‖Asum F χ C₀‖ ^ 2) / X.card ≤
      3 * (CS' * Real.log q + K * (K * (CL' * (p / 𝒜.card + 1))) + 1) := by
    rw [div_le_iff₀ hX0]
    refine h2.trans ?_
    have hS' := (div_le_iff₀ hX0).mp hSb
    have hT' := (div_le_iff₀ hX0).mp hTb
    have hB' : ∑ k ∈ Finset.range K, ∑ χ ∈ X, ‖Bf k χ‖ ^ 2 ≤
        K * (CL' * (p / 𝒜.card + 1) * X.card) := by
      calc ∑ k ∈ Finset.range K, ∑ χ ∈ X, ‖Bf k χ‖ ^ 2
          ≤ ∑ k ∈ Finset.range K, CL' * (p / 𝒜.card + 1) * X.card :=
            Finset.sum_le_sum fun k hk => (div_le_iff₀ hX0).mp (hBb k hk)
        _ = K * (CL' * (p / 𝒜.card + 1) * X.card) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : K * ∑ k ∈ Finset.range K, ∑ χ ∈ X, ‖Bf k χ‖ ^ 2 ≤
        K * (K * (CL' * (p / 𝒜.card + 1) * X.card)) := mul_le_mul_of_nonneg_left hB' hK0
    nlinarith
  have hKK : (K : ℝ) * K ≤ 40000 * (1 + Real.log p) ^ 2 := by
    have := mul_self_le_mul_self hK0 hKle
    linarith [show (200 * (1 + Real.log p)) * (200 * (1 + Real.log p)) =
      40000 * (1 + Real.log p) ^ 2 by ring]
  have hfin : secondMoment F p j ≤ 12 * (CS' * Real.log q +
      (40000 * (1 + Real.log p) ^ 2) * (CL' * (2 * (p / 𝒜.card))) + 1) := by
    refine h1.trans ?_
    have h3 : K * (K * (CL' * (p / 𝒜.card + 1))) ≤
        (40000 * (1 + Real.log p) ^ 2) * (CL' * (2 * (p / 𝒜.card))) := by
      rw [← mul_assoc]
      exact mul_le_mul hKK (mul_le_mul_of_nonneg_left hpm hCL) (by positivity) (by positivity)
    linarith
  refine hfin.trans ?_
  have hpm0 : 0 ≤ (p : ℝ) / 𝒜.card * (1 + Real.log p) ^ 2 := by positivity
  nlinarith

end L1A

namespace MixU

variable {M : ℕ} [NeZero M] (F : Newform M 2)

lemma pair_bound_small (p i : ℕ) [hpf : Fact p.Prime] (S : Finset ℕ) (V₁ V₂ : ℝ) (h1 : 1 ≤ V₁)
    (h12 : V₁ ≤ V₂) (hS : ∀ n ∈ S, V₁ ≤ n ∧ (n : ℝ) ≤ V₂ ∧ ¬ p ∣ n)
    (hVQ : V₂ ≤ (p : ℝ) ^ i) (Cl : ℝ)
    (hline : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)))
    (Ct : ℝ)
    (htail : (∑ ab ∈ (Finset.Icc 1 (p ^ i) ×ˢ Finset.Icc 1 (p ^ i)).filter (fun ab =>
            Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧ (1 : ℝ) < (ab.1 * ab.2 : ℝ) ∧
              (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)),
          ((ab.1.divisors.card : ℝ) ^ 2 * (ab.2.divisors.card : ℝ) ^ 2 *
            (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2))) ≤ Ct) :
    ∑ nm ∈ (S ×ˢ S).filter (fun nm => (∃ η ∈ Delta p i,
        (nm.1 : ZMod (p ^ i)) = η * (nm.2 : ZMod (p ^ i))) ∧
        ((nm.1 / Nat.gcd nm.1 nm.2 : ℕ) : ℝ) * ((nm.2 / Nat.gcd nm.1 nm.2 : ℕ) : ℝ) ≤
          ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)),
      ‖lam F nm.1‖ / Real.sqrt nm.1 * (‖lam F nm.2‖ / Real.sqrt nm.2) ≤
      Cl * (1 + Real.log (V₂ / V₁)) * (1 + Ct) := by
  classical
  have hpp := hpf.out
  have hV₂ : 1 ≤ V₂ := h1.trans h12
  -- `Cl ≥ 0`
  have hCl : 0 ≤ Cl := by
    have h := hline 1 1 le_rfl le_rfl 1 1 le_rfl le_rfl
    have h0 : 0 ≤ ∑ l ∈ (Finset.Icc 1 ⌊(1 : ℝ)⌋₊).filter (fun l : ℕ => (1 : ℝ) ≤ (l : ℝ)),
        ‖lam F (1 * l) * lam F (1 * l)‖ / l := Finset.sum_nonneg fun _ _ => by positivity
    have e : Cl * ((Nat.divisors 1).card : ℝ) ^ 2 * ((Nat.divisors 1).card : ℝ) ^ 2 *
        (1 + Real.log (1 / 1)) = Cl := by simp
    linarith
  set f : ℕ → ℕ → ℝ := fun n m => ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m)
  have hf0 : ∀ n m, 0 ≤ f n m := fun n m => by positivity
  set cond : ℕ × ℕ → Prop := fun nm =>
    ∃ η ∈ Delta p i, (nm.1 : ZMod (p ^ i)) = η * (nm.2 : ZMod (p ^ i))
  set R := (S ×ˢ S).filter (fun nm => cond nm ∧
        ((nm.1 / Nat.gcd nm.1 nm.2 : ℕ) : ℝ) * ((nm.2 / Nat.gcd nm.1 nm.2 : ℕ) : ℝ) ≤
          ((p : ℝ) ^ i) ^ (1 / 4 : ℝ))
  set φ : ℕ × ℕ → ℕ × ℕ := fun nm => (nm.1 / Nat.gcd nm.1 nm.2, nm.2 / Nat.gcd nm.1 nm.2)
  set T := ((Finset.Icc 1 (p ^ i)) ×ˢ (Finset.Icc 1 (p ^ i))).filter (fun ab =>
    Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧
      (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ))
  -- the facts about a pair in `R`
  have hR : ∀ nm ∈ R, 1 ≤ nm.1 ∧ 1 ≤ nm.2 ∧ (V₁ ≤ nm.1 ∧ (nm.1 : ℝ) ≤ V₂) ∧
      (V₁ ≤ nm.2 ∧ (nm.2 : ℝ) ≤ V₂) ∧ ¬ p ∣ nm.1 ∧ ¬ p ∣ nm.2 ∧ cond nm := by
    intro nm hnm
    obtain ⟨hnm, hc, -⟩ := Finset.mem_filter.mp hnm
    obtain ⟨hn, hm⟩ := Finset.mem_product.mp hnm
    obtain ⟨a1, a2, a3⟩ := hS _ hn
    obtain ⟨b1, b2, b3⟩ := hS _ hm
    have : (1 : ℝ) ≤ nm.1 := h1.trans a1
    have : (1 : ℝ) ≤ nm.2 := h1.trans b1
    exact ⟨by exact_mod_cast ‹(1 : ℝ) ≤ nm.1›, by exact_mod_cast ‹(1 : ℝ) ≤ nm.2›,
      ⟨a1, a2⟩, ⟨b1, b2⟩, a3, b3, hc⟩
  have hmaps : ∀ nm ∈ R, φ nm ∈ T := by
    intro nm hnm
    obtain ⟨hn1, hm1, ⟨-, hn2⟩, ⟨-, hm2⟩, hpn, hpm, η, hη, hcong⟩ := hR nm hnm
    show (nm.1 / Nat.gcd nm.1 nm.2, nm.2 / Nat.gcd nm.1 nm.2) ∈ T
    set g := Nat.gcd nm.1 nm.2
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn1
    have hna : nm.1 = g * (nm.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hmb : nm.2 = g * (nm.2 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have ha1 : 1 ≤ nm.1 / g := Nat.div_pos (Nat.gcd_le_left _ hn1) hg
    have hb1 : 1 ≤ nm.2 / g := Nat.div_pos (Nat.gcd_le_right _ hm1) hg
    have hcop : Nat.Coprime (nm.1 / g) (nm.2 / g) := Nat.coprime_div_gcd_div_gcd hg
    have hpg : ¬ p ∣ g := fun h => hpn (h.trans (Nat.gcd_dvd_left _ _))
    have hpa : ¬ p ∣ nm.1 / g := fun h => hpn (hna ▸ dvd_mul_of_dvd_right h g)
    have hpb : ¬ p ∣ nm.2 / g := fun h => hpm (hmb ▸ dvd_mul_of_dvd_right h g)
    have hgu : IsUnit (g : ZMod (p ^ i)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact (((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpg).symm).pow_right i
    have htame : IsTame p i (((nm.1 / g : ℕ) : ℚ) / (nm.2 / g : ℕ)) := by
      refine tame_of p i _ _ hb1 hcop hpa hpb η hη ?_
      have h' : (g : ZMod (p ^ i)) * ((nm.1 / g : ℕ) : ZMod (p ^ i)) =
          (g : ZMod (p ^ i)) * ((η : ZMod (p ^ i)) * ((nm.2 / g : ℕ) : ZMod (p ^ i))) := by
        have e1 : ((nm.1 : ℕ) : ZMod (p ^ i)) = (g : ZMod (p ^ i)) * ((nm.1 / g : ℕ) : ZMod (p ^ i)) := by
          conv_lhs => rw [hna]
          push_cast; ring
        have e2 : ((nm.2 : ℕ) : ZMod (p ^ i)) = (g : ZMod (p ^ i)) * ((nm.2 / g : ℕ) : ZMod (p ^ i)) := by
          conv_lhs => rw [hmb]
          push_cast; ring
        rw [← e1, hcong, e2]; ring
      exact hgu.mul_left_cancel h'
    have hle1 : nm.1 / g ≤ nm.1 := Nat.div_le_self _ _
    have hle2 : nm.2 / g ≤ nm.2 := Nat.div_le_self _ _
    have hn' : (nm.1 : ℝ) ≤ (p : ℝ) ^ i := hn2.trans hVQ
    have hm' : (nm.2 : ℝ) ≤ (p : ℝ) ^ i := hm2.trans hVQ
    have hnQ : nm.1 ≤ p ^ i := by exact_mod_cast hn'
    have hmQ : nm.2 ≤ p ^ i := by exact_mod_cast hm'
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩,
      Finset.mem_Icc.mpr ⟨hb1, by omega⟩⟩, hcop, htame, ?_⟩
    exact (Finset.mem_filter.mp hnm).2.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set D : ℕ → ℝ := fun a => (a.divisors.card : ℝ) ^ 2
  have hlogV : 0 ≤ Real.log (V₂ / V₁) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hfib : ∀ ab ∈ T, ∑ nm ∈ R.filter (fun nm => φ nm = ab), f nm.1 nm.2 ≤
      Cl * D ab.1 * D ab.2 * (1 + Real.log (V₂ / V₁)) / Real.sqrt (ab.1 * ab.2) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨hab1, -, -⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    set H : ℝ := max 1 (V₁ / min (a : ℝ) b)
    set H' : ℝ := V₂ / max (a : ℝ) b
    set G := (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ))
    have hmin : 0 < min (a : ℝ) b := lt_min (by linarith) (by linarith)
    have hmax : 0 < max (a : ℝ) b := lt_max_of_lt_left (by linarith)
    have hsub : R.filter (fun nm => φ nm = (a, b)) ⊆ G.image (fun g => (g * a, g * b)) := by
      intro nm hnm
      obtain ⟨hnmR, hφ⟩ := Finset.mem_filter.mp hnm
      obtain ⟨hn1, hm1, ⟨hn0, hn2⟩, ⟨hm0, hm2⟩, -, -, -⟩ := hR nm hnmR
      have hφ1 : nm.1 / Nat.gcd nm.1 nm.2 = a := congrArg Prod.fst hφ
      have hφ2 : nm.2 / Nat.gcd nm.1 nm.2 = b := congrArg Prod.snd hφ
      set g := Nat.gcd nm.1 nm.2
      have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn1
      have hna : nm.1 = g * a := by rw [← hφ1, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      have hmb : nm.2 = g * b := by rw [← hφ2, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      refine Finset.mem_image.mpr ⟨g, ?_, ?_⟩
      · have hga : (g : ℝ) * a ≤ V₂ := by
          have : ((g * a : ℕ) : ℝ) ≤ V₂ := hna ▸ hn2
          push_cast at this; exact this
        have hgb : (g : ℝ) * b ≤ V₂ := by
          have : ((g * b : ℕ) : ℝ) ≤ V₂ := hmb ▸ hm2
          push_cast at this; exact this
        have hga' : V₁ ≤ (g : ℝ) * a := by
          have : V₁ ≤ ((g * a : ℕ) : ℝ) := hna ▸ hn0
          push_cast at this; exact this
        have hgb' : V₁ ≤ (g : ℝ) * b := by
          have : V₁ ≤ ((g * b : ℕ) : ℝ) := hmb ▸ hm0
          push_cast at this; exact this
        have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg, Nat.le_floor ?_⟩, ?_⟩
        · rw [le_div_iff₀ hmax]
          rcases max_choice (a : ℝ) b with h | h <;> rw [h] <;> linarith
        · refine max_le (by exact_mod_cast hg) ?_
          rw [div_le_iff₀ hmin]
          rcases min_choice (a : ℝ) b with h | h <;> rw [h] <;> linarith
      · exact Prod.ext hna.symm hmb.symm
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf0 _ _).trans ?_
    rw [Finset.sum_image (fun g _ g' _ h => by
      have := congrArg Prod.fst h
      exact Nat.eq_of_mul_eq_mul_right ha1 this)]
    have hterm : ∀ g ∈ G, f (g * a) (g * b) =
        ‖lam F (a * g) * lam F (b * g)‖ / g / Real.sqrt (a * b) := by
      intro g hg
      have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
      have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
      simp only [f]
      have hs : Real.sqrt ((g * a : ℕ) : ℝ) * Real.sqrt ((g * b : ℕ) : ℝ) =
          g * Real.sqrt (a * b) := by
        push_cast
        rw [← Real.sqrt_mul (by positivity), show (g : ℝ) * a * (g * b) = g ^ 2 * (a * b) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hg0.le]
      rw [norm_mul, mul_comm a g, mul_comm b g]
      rw [div_mul_div_comm, hs]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hsq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff_of_pos_right hsq]
    by_cases hHH : H ≤ H'
    · have hl := hline a b ha1 hb1 H H' (le_max_left _ _) hHH
      refine hl.trans ?_
      have hH0 : 0 < H := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hrat : H' / H ≤ V₂ / V₁ := by
        have hHge : V₁ / max (a : ℝ) b ≤ H :=
          le_trans (div_le_div_of_nonneg_left (by linarith) hmin (min_le_max)) (le_max_right _ _)
        rw [div_le_div_iff₀ hH0 (by linarith)]
        have : V₁ ≤ H * max (a : ℝ) b := by rwa [div_le_iff₀ hmax] at hHge
        simp only [H']
        rw [div_mul_eq_mul_div, div_le_iff₀ hmax]
        nlinarith
      have hlog : Real.log (H' / H) ≤ Real.log (V₂ / V₁) :=
        Real.log_le_log (div_pos (by linarith) hH0) hrat
      have hD : 0 ≤ Cl * D a * D b := by simp only [D]; positivity
      simp only [D] at hD ⊢
      exact mul_le_mul_of_nonneg_left (by linarith) hD
    · have hG : G = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
        obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
        have h3 : (l : ℝ) ≤ H' := by
          have := (Finset.mem_Icc.mp hl1).2
          have h4 : (l : ℝ) ≤ ⌊H'⌋₊ := by exact_mod_cast this
          exact h4.trans (Nat.floor_le (by positivity))
        exact hHH (hl2.trans h3)
      rw [hG, Finset.sum_empty]
      simp only [D]; positivity
  refine (Finset.sum_le_sum hfib).trans ?_
  have e : ∀ ab ∈ T, Cl * D ab.1 * D ab.2 * (1 + Real.log (V₂ / V₁)) / Real.sqrt (ab.1 * ab.2) =
      Cl * (1 + Real.log (V₂ / V₁)) * (D ab.1 * D ab.2 / Real.sqrt (ab.1 * ab.2)) := by
    intro ab _; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun ab => (1 : ℝ) < (ab.1 * ab.2 : ℝ)), add_comm]
  refine add_le_add ?_ ?_
  · calc ∑ ab ∈ T.filter (fun ab => ¬ (1 : ℝ) < (ab.1 * ab.2 : ℝ)),
          D ab.1 * D ab.2 / Real.sqrt (ab.1 * ab.2)
        ≤ ∑ ab ∈ ({(1, 1)} : Finset (ℕ × ℕ)), D ab.1 * D ab.2 / Real.sqrt (ab.1 * ab.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by simp only [D]; positivity
          intro ab hab
          obtain ⟨hT, hlt⟩ := Finset.mem_filter.mp hab
          obtain ⟨hab1, -, -⟩ := Finset.mem_filter.mp hT
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab1
          have ha1 : 1 ≤ ab.1 := (Finset.mem_Icc.mp ha).1
          have hb1 : 1 ≤ ab.2 := (Finset.mem_Icc.mp hb).1
          push_neg at hlt
          have : ab.1 * ab.2 ≤ 1 := by exact_mod_cast hlt
          have h1 : ab.1 = 1 := by nlinarith
          have h2 : ab.2 = 1 := by nlinarith
          simp [Prod.ext_iff, h1, h2]
      _ = 1 := by simp [D]
  · refine le_trans ?_ htail
    refine le_trans (Finset.sum_le_sum fun ab hab => (show D ab.1 * D ab.2 / Real.sqrt (ab.1 * ab.2) ≤
        D ab.1 * D ab.2 * (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2) from ?_)) ?_
    · have h1 := (Finset.mem_filter.mp hab).2
      have hl : 0 ≤ Real.log ((ab.1 : ℝ) * ab.2) := Real.log_nonneg h1.le
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact le_mul_of_one_le_right (by simp only [D]; positivity) (by linarith)
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ab hab _ => ?_
      · intro ab hab
        obtain ⟨hT, hlt⟩ := Finset.mem_filter.mp hab
        obtain ⟨hab1, hcop, htame, hQ4⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_filter.mpr ⟨hab1, hcop, htame, hlt, hQ4⟩
      · have h1 := (Finset.mem_filter.mp hab).2.2.2.1
        have hl : 0 ≤ Real.log ((ab.1 : ℝ) * ab.2) := Real.log_nonneg h1.le
        have : 0 ≤ 1 + Real.log ((ab.1 : ℝ) * ab.2) := by linarith
        positivity

end MixU

namespace SB

variable {M : ℕ} [NeZero M] (F : Newform M 2)

/-- fourth moment from Deligne's bound: `Σ_{a ≤ X} |λ(a)|⁴ ≤ X (1 + log X)^15` -/
lemma lam_fourth (X : ℝ) (hX : 1 ≤ X) :
    ∑ a ∈ Finset.Icc 1 ⌊X⌋₊, ‖lam F a‖ ^ 4 ≤ X * (1 + Real.log X) ^ 15 := by
  have hI : Finset.Icc 1 ⌊X⌋₊ = Finset.Ioc 0 ⌊X⌋₊ := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]
  have hz := ArithmeticFunction.sum_Ioc_zeta_pow_le_mul_one_add_log_pow (2 ^ 4) hX
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) (hz.trans (le_of_eq (by norm_num)))
  have ha1 : 1 ≤ a := (Finset.mem_Ioc.mp ha).1
  have h1 : ‖lam F a‖ ^ 4 ≤ (a.divisors.card : ℝ) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) (deligne_bound F a ha1) 4
  have h2 : ((a.divisors.card : ℝ) ^ 4) ≤
      (((ArithmeticFunction.zeta ^ 2 ^ 4 : ArithmeticFunction ℕ) a : ℕ) : ℝ) := by
    exact_mod_cast ArithmeticFunction.card_divisors_pow_le_zeta_pow 4 (by omega)
  exact h1.trans h2

/-- two reduced ratios of proportional positive pairs agree -/
lemma ratio_eq (n m n' m' : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hn' : 1 ≤ n') (hm' : 1 ≤ m')
    (h : n * m' = n' * m) :
    (n / Nat.gcd n m, m / Nat.gcd n m) = (n' / Nat.gcd n' m', m' / Nat.gcd n' m') := by
  set g := Nat.gcd n m
  set g' := Nat.gcd n' m'
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hg' : 0 < g' := Nat.gcd_pos_of_pos_left _ hn'
  have hna : n = g * (n / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hmb : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hna' : n' = g' * (n' / g') := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hmb' : m' = g' * (m' / g') := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hc : Nat.Coprime (n / g) (m / g) := Nat.coprime_div_gcd_div_gcd hg
  have hc' : Nat.Coprime (n' / g') (m' / g') := Nat.coprime_div_gcd_div_gcd hg'
  set a := n / g
  set b := m / g
  set a' := n' / g'
  set b' := m' / g'
  have ha : 0 < a := Nat.div_pos (Nat.gcd_le_left _ hn) hg
  have ha' : 0 < a' := Nat.div_pos (Nat.gcd_le_left _ hn') hg'
  have hab : a * b' = a' * b := by
    have : (g * g') * (a * b') = (g * g') * (a' * b) := by
      have := h; rw [hna, hmb, hna', hmb'] at this; linarith [this]
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg hg') this
  have h1 : a ∣ a' := hc.dvd_of_dvd_mul_right ⟨b', by rw [← hab]⟩
  have h2 : a' ∣ a := hc'.dvd_of_dvd_mul_right ⟨b, by rw [hab]⟩
  have haa : a = a' := Nat.dvd_antisymm h1 h2
  have hbb : b = b' := by
    rw [haa] at hab
    exact (Nat.eq_of_mul_eq_mul_left ha' hab).symm
  rw [haa, hbb]

/-- the lattice `x ≡ η y (mod p^i)` -/
def latEta (Q : ℕ) (η : ZMod Q) : AddSubgroup (ℤ × ℤ) :=
  (AddMonoidHom.mk' (fun v : ℤ × ℤ => ((v.1 : ZMod Q) - η * (v.2 : ZMod Q)))
    (fun v w => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)).ker

lemma mem_latEta (Q : ℕ) (η : ZMod Q) (v : ℤ × ℤ) :
    v ∈ latEta Q η ↔ (v.1 : ZMod Q) = η * (v.2 : ZMod Q) := by
  simp [latEta, sub_eq_zero]

lemma index_latEta (Q : ℕ) [NeZero Q] (η : ZMod Q) : (latEta Q η).index = Q := by
  rw [latEta, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr]
  · rw [AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]
  · intro c
    exact ⟨((c.val : ℤ), 0), by simp⟩

/-- `Σ_{l ∈ [x, 2x)} 1` type bound packaged: the spanning piece via two Cauchy–Schwarz steps -/
lemma span_piece (P : Finset (ℕ × ℕ)) (k l : ℕ)
    (hP : ∀ x ∈ P, 2 ^ k ≤ x.1 ∧ x.1 < 2 ^ (k + 1) ∧ 2 ^ l ≤ x.2 ∧ x.2 < 2 ^ (l + 1))
    (h1 : Set.InjOn Prod.fst (P : Set (ℕ × ℕ))) (h2 : Set.InjOn Prod.snd (P : Set (ℕ × ℕ)))
    (N : ℝ) (hN : (P.card : ℝ) ≤ N) (Lk : ℝ) (hLk : 0 ≤ Lk)
    (hL1 : ∑ a ∈ Finset.Icc 1 (2 ^ (k + 1)), ‖lam F a‖ ^ 4 ≤ 2 ^ (k + 1) * Lk)
    (hL2 : ∑ a ∈ Finset.Icc 1 (2 ^ (l + 1)), ‖lam F a‖ ^ 4 ≤ 2 ^ (l + 1) * Lk) :
    (∑ x ∈ P, ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2)) ^ 2 ≤
      2 * N * Lk / Real.sqrt ((2 : ℝ) ^ k * 2 ^ l) := by
  set s : ℝ := Real.sqrt ((2 : ℝ) ^ k * 2 ^ l)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = (2 : ℝ) ^ k * 2 ^ l := Real.sq_sqrt (by positivity)
  set g : ℕ × ℕ → ℝ := fun x => ‖lam F x.1‖ * ‖lam F x.2‖
  have hpt : ∀ x ∈ P, ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2) ≤ g x / s := by
    intro x hx
    obtain ⟨a1, -, b1, -⟩ := hP x hx
    have e : ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2) =
        g x / Real.sqrt ((x.1 : ℝ) * x.2) := by
      simp only [g]; rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    rw [e]
    refine div_le_div_of_nonneg_left (by positivity) hs (Real.sqrt_le_sqrt ?_)
    have : (2 : ℝ) ^ k ≤ x.1 := by exact_mod_cast a1
    have : (2 : ℝ) ^ l ≤ x.2 := by exact_mod_cast b1
    exact mul_le_mul ‹_› ‹_› (by positivity) (by positivity)
  have hsum : ∑ x ∈ P, ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2) ≤
      (∑ x ∈ P, g x) / s := by
    rw [Finset.sum_div]; exact Finset.sum_le_sum hpt
  have hcs1 : (∑ x ∈ P, g x) ^ 2 ≤ P.card * ∑ x ∈ P, g x ^ 2 := sq_sum_le_card_mul_sum_sq
  have hcs2 : (∑ x ∈ P, ‖lam F x.1‖ ^ 2 * ‖lam F x.2‖ ^ 2) ^ 2 ≤
      (∑ x ∈ P, (‖lam F x.1‖ ^ 2) ^ 2) * ∑ x ∈ P, (‖lam F x.2‖ ^ 2) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq P _ _
  have hproj1 : ∑ x ∈ P, (‖lam F x.1‖ ^ 2) ^ 2 ≤ 2 ^ (k + 1) * Lk := by
    refine le_trans ?_ hL1
    rw [← Finset.sum_image (f := fun a => (‖lam F a‖ ^ 2) ^ 2) (fun x hx y hy h => h1 hx hy h)]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
      (le_of_eq (Finset.sum_congr rfl fun _ _ => by ring))
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨a1, a2, -, -⟩ := hP x hx
    exact Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_two_pow) a1, a2.le⟩
  have hproj2 : ∑ x ∈ P, (‖lam F x.2‖ ^ 2) ^ 2 ≤ 2 ^ (l + 1) * Lk := by
    refine le_trans ?_ hL2
    rw [← Finset.sum_image (f := fun a => (‖lam F a‖ ^ 2) ^ 2) (fun x hx y hy h => h2 hx hy h)]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
      (le_of_eq (Finset.sum_congr rfl fun _ _ => by ring))
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨-, -, b1, b2⟩ := hP x hx
    exact Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_two_pow) b1, b2.le⟩
  have hg2 : ∑ x ∈ P, g x ^ 2 ≤ 2 * s * Lk := by
    have e : ∑ x ∈ P, g x ^ 2 = ∑ x ∈ P, ‖lam F x.1‖ ^ 2 * ‖lam F x.2‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ => by simp only [g]; ring
    rw [e]
    have h0 : 0 ≤ ∑ x ∈ P, ‖lam F x.1‖ ^ 2 * ‖lam F x.2‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsq : (∑ x ∈ P, ‖lam F x.1‖ ^ 2 * ‖lam F x.2‖ ^ 2) ^ 2 ≤ (2 * s * Lk) ^ 2 := by
      refine hcs2.trans ?_
      have : (2 * s * Lk) ^ 2 = (2 ^ (k + 1) * Lk) * (2 ^ (l + 1) * Lk) := by
        rw [mul_pow, mul_pow, hs2]; ring
      rw [this]
      exact mul_le_mul hproj1 hproj2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    exact (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num)).mp hsq
  have hg0 : 0 ≤ ∑ x ∈ P, g x := Finset.sum_nonneg fun _ _ => by positivity
  have hf0 : 0 ≤ ∑ x ∈ P, ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc (∑ x ∈ P, ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2)) ^ 2
      ≤ ((∑ x ∈ P, g x) / s) ^ 2 := pow_le_pow_left₀ hf0 hsum 2
    _ = (∑ x ∈ P, g x) ^ 2 / s ^ 2 := by rw [div_pow]
    _ ≤ (P.card * (2 * s * Lk)) / s ^ 2 := by
        refine div_le_div_of_nonneg_right (hcs1.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hg2 (Nat.cast_nonneg _)
    _ ≤ (N * (2 * s * Lk)) / s ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hN (by positivity)
    _ = 2 * N * Lk / s := by field_simp


/-- the line piece: the multiples `(g a, g b)` with `g a ∈ [X, 2X]` -/
lemma line_piece (Cl : ℝ) (hCl : 0 ≤ Cl)
    (hline : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)))
    (a b : ℕ) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (X : ℝ) (hX : 1 ≤ X) (T : Finset (ℕ × ℕ))
    (hT : ∀ x ∈ T, ∃ g : ℕ, 1 ≤ g ∧ x = (g * a, g * b) ∧ X ≤ (g : ℝ) * a ∧
      (g : ℝ) * a ≤ 2 * X) :
    ∑ x ∈ T, ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2) ≤
      Cl * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log 2) /
        Real.sqrt (a * b) := by
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have ha0 : (0 : ℝ) < a := by linarith
  set H : ℝ := max 1 (X / a)
  set H' : ℝ := 2 * X / a
  set G := (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ))
  set f : ℕ × ℕ → ℝ := fun x => ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2)
  have hsub : T ⊆ G.image (fun g => (g * a, g * b)) := by
    intro x hx
    obtain ⟨g, hg1, rfl, h1, h2⟩ := hT x hx
    refine Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, Nat.le_floor ?_⟩,
      max_le (by exact_mod_cast hg1) ?_⟩, rfl⟩
    · rw [le_div_iff₀ ha0]; exact h2
    · rw [div_le_iff₀ ha0]; exact h1
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [Finset.sum_image (fun g _ g' _ h => by
      have := congrArg Prod.fst h
      exact Nat.eq_of_mul_eq_mul_right ha1 this)]
  have hterm : ∀ g ∈ G, f (g * a, g * b) =
      ‖lam F (a * g) * lam F (b * g)‖ / g / Real.sqrt (a * b) := by
    intro g hg
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
    simp only [f]
    have hs : Real.sqrt ((g * a : ℕ) : ℝ) * Real.sqrt ((g * b : ℕ) : ℝ) =
        g * Real.sqrt (a * b) := by
      push_cast
      rw [← Real.sqrt_mul (by positivity), show (g : ℝ) * a * (g * b) = g ^ 2 * (a * b) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hg0.le]
    rw [norm_mul, mul_comm a g, mul_comm b g]
    rw [div_mul_div_comm, hs]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff_of_pos_right hsq]
  have hD : 0 ≤ Cl * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 := by positivity
  by_cases hHH : H ≤ H'
  · refine (hline a b ha1 hb1 H H' (le_max_left _ _) hHH).trans ?_
    have hH0 : 0 < H := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hrat : H' / H ≤ 2 := by
      rw [div_le_iff₀ hH0]
      have : X / a ≤ H := le_max_right _ _
      have e : H' = 2 * (X / a) := by simp only [H']; ring
      rw [e]; linarith
    have hlog : Real.log (H' / H) ≤ Real.log 2 :=
      Real.log_le_log (div_pos (by simp only [H']; positivity) hH0) hrat
    exact mul_le_mul_of_nonneg_left (by linarith) hD
  · have hG : G = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
      have h3 : (l : ℝ) ≤ H' := by
        have := (Finset.mem_Icc.mp hl1).2
        have h4 : (l : ℝ) ≤ ⌊H'⌋₊ := by exact_mod_cast this
        exact h4.trans (Nat.floor_le (by simp only [H']; positivity))
      exact hHH (hl2.trans h3)
    rw [hG, Finset.sum_empty]
    have : 0 ≤ 1 + Real.log 2 := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2); linarith
    positivity

/-- `d(a)² d(b)² / √(ab) ≤ C_d⁴ Q^{-9/80}` once `ab > Q^{1/4}` -/
lemma div_bound (Cd : ℝ) (hCd : 0 ≤ Cd)
    (hd : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ (1 / 40 : ℝ)) (a b : ℕ) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (Q : ℝ) (hQ : 0 < Q) (hab : Q ^ (1 / 4 : ℝ) < (a : ℝ) * b) :
    (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 / Real.sqrt (a * b) ≤
      Cd ^ 4 * Q ^ (-(9 / 80 : ℝ)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hab0 : (0 : ℝ) < a * b := mul_pos ha' hb'
  have h1 : (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 ≤
      Cd ^ 4 * ((a : ℝ) * b) ^ (1 / 20 : ℝ) := by
    have e1 := hd a
    have e2 := hd b
    have : (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 ≤
        (Cd * (a : ℝ) ^ (1 / 40 : ℝ)) ^ 2 * (Cd * (b : ℝ) ^ (1 / 40 : ℝ)) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) e1 2) (pow_le_pow_left₀ (by positivity) e2 2)
        (by positivity) (by positivity)
    refine this.trans (le_of_eq ?_)
    rw [Real.mul_rpow ha'.le hb'.le]
    have ea : ((a : ℝ) ^ (1 / 40 : ℝ)) ^ 2 = (a : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha'.le]; norm_num
    have eb : ((b : ℝ) ^ (1 / 40 : ℝ)) ^ 2 = (b : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb'.le]; norm_num
    rw [mul_pow, mul_pow, ea, eb]; ring
  have hs : Real.sqrt ((a : ℝ) * b) = ((a : ℝ) * b) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  calc (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 / Real.sqrt (a * b)
      ≤ Cd ^ 4 * ((a : ℝ) * b) ^ (1 / 20 : ℝ) / ((a : ℝ) * b) ^ (1 / 2 : ℝ) := by
        rw [hs]; exact div_le_div_of_nonneg_right h1 (by positivity)
    _ = Cd ^ 4 * ((a : ℝ) * b) ^ (-(9 / 20 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_sub hab0]; norm_num
    _ ≤ Cd ^ 4 * (Q ^ (1 / 4 : ℝ)) ^ (-(9 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hab.le
          (by norm_num)) (by positivity)
    _ = Cd ^ 4 * Q ^ (-(9 / 80 : ℝ)) := by
        rw [← Real.rpow_mul hQ.le]; norm_num

/-- one rectangle and one residue: the spanning case or the line case -/
lemma piece_bound (p i : ℕ) [hpf : Fact p.Prime] (V : ℝ) (hV : 1 ≤ V)
    (hVQ : V < (p : ℝ) ^ i)
    (Clc : ℝ) (hLC : ∀ Λ : AddSubgroup (ℤ × ℤ), Λ.FiniteIndex → ∀ y₁ y₂ U₁ U₂ : ℝ,
      0 ≤ U₁ → 0 ≤ U₂ → ((∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
        |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) →
          (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ Clc * (U₁ * U₂ / Λ.index)))
    (hClc : 0 ≤ Clc) (Cl : ℝ) (hCl : 0 ≤ Cl)
    (hline : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)))
    (Cd : ℝ) (hCd : 0 ≤ Cd) (hd : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ (1 / 40 : ℝ))
    (η : (ZMod (p ^ i))ˣ) (k l : ℕ) (P : Finset (ℕ × ℕ))
    (hP : ∀ x ∈ P, 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ (x.1 : ℝ) ≤ V ∧ (x.2 : ℝ) ≤ V ∧
      (x.1 : ZMod (p ^ i)) = η * (x.2 : ZMod (p ^ i)) ∧ Nat.log 2 x.1 = k ∧ Nat.log 2 x.2 = l ∧
      ¬ (((x.1 / Nat.gcd x.1 x.2 : ℕ) : ℝ) * ((x.2 / Nat.gcd x.1 x.2 : ℕ) : ℝ) ≤
          ((p : ℝ) ^ i) ^ (1 / 4 : ℝ))) :
    ∑ x ∈ P, ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2) ≤
      Real.sqrt (2 * Clc * (V / (p : ℝ) ^ i) * (1 + Real.log (2 * V)) ^ 15) +
        Cl * Cd ^ 4 * (1 + Real.log 2) * ((p : ℝ) ^ i) ^ (-(9 / 80 : ℝ)) := by
  have hpp := hpf.out
  set Q : ℝ := (p : ℝ) ^ i
  have hQ0 : 0 < Q := by have := hpp.pos; positivity
  set f : ℕ × ℕ → ℝ := fun x => ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2)
  have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hB1 : 0 ≤ Real.sqrt (2 * Clc * (V / Q) * (1 + Real.log (2 * V)) ^ 15) := Real.sqrt_nonneg _
  have hB2 : 0 ≤ Cl * Cd ^ 4 * (1 + Real.log 2) * Q ^ (-(9 / 80 : ℝ)) := by positivity
  -- rectangle bounds
  have hbox : ∀ x ∈ P, 2 ^ k ≤ x.1 ∧ x.1 < 2 ^ (k + 1) ∧ 2 ^ l ≤ x.2 ∧ x.2 < 2 ^ (l + 1) := by
    intro x hx
    obtain ⟨h1, h2, -, -, -, hk, hl, -⟩ := hP x hx
    refine ⟨hk ▸ Nat.pow_log_le_self 2 (by omega), hk ▸ Nat.lt_pow_succ_log_self (by norm_num) _,
      hl ▸ Nat.pow_log_le_self 2 (by omega), hl ▸ Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have hkV : (2 : ℝ) ^ k ≤ V ∨ P = ∅ := by
    rcases P.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inr h
    · left
      have := (hbox x hx).1
      have h' : ((2 ^ k : ℕ) : ℝ) ≤ x.1 := by exact_mod_cast this
      push_cast at h'; linarith [(hP x hx).2.2.1]
  have hlV : (2 : ℝ) ^ l ≤ V ∨ P = ∅ := by
    rcases P.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inr h
    · left
      have := (hbox x hx).2.2.1
      have h' : ((2 ^ l : ℕ) : ℝ) ≤ x.2 := by exact_mod_cast this
      push_cast at h'; linarith [(hP x hx).2.2.2.1]
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · rw [hPe, Finset.sum_empty]; positivity
  have hkV' : (2 : ℝ) ^ k ≤ V := hkV.resolve_right hPne.ne_empty
  have hlV' : (2 : ℝ) ^ l ≤ V := hlV.resolve_right hPne.ne_empty
  -- coordinates below `Q` (as naturals)
  have hltQ : ∀ x ∈ P, x.1 < p ^ i ∧ x.2 < p ^ i := by
    intro x hx
    obtain ⟨-, -, h3, h4, -⟩ := hP x hx
    have a1 : (x.1 : ℝ) < ((p ^ i : ℕ) : ℝ) := by push_cast; linarith
    have a2 : (x.2 : ℝ) < ((p ^ i : ℕ) : ℝ) := by push_cast; linarith
    exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
  by_cases hspan : ∃ x ∈ P, ∃ y ∈ P, x.1 * y.2 ≠ x.2 * y.1
  · -- spanning case
    refine le_trans ?_ (le_add_of_nonneg_right hB2)
    obtain ⟨x, hx, y, hy, hxy⟩ := hspan
    set Λ := latEta (p ^ i) (η : ZMod (p ^ i))
    have hidx : Λ.index = p ^ i := index_latEta _ _
    have hfi : Λ.FiniteIndex := ⟨by rw [hidx]; exact pow_ne_zero _ hpp.ne_zero⟩
    have hmemΛ : ∀ z ∈ P, ((z.1 : ℤ), (z.2 : ℤ)) ∈ Λ := by
      intro z hz
      rw [mem_latEta]
      have := (hP z hz).2.2.2.2.1
      push_cast; exact_mod_cast this
    have hcount := hLC Λ hfi (2 ^ k) (2 ^ l) (2 ^ k) (2 ^ l) (by positivity) (by positivity)
      ⟨_, hmemΛ x hx, _, hmemΛ y hy, by
        intro h
        apply hxy
        have : ((x.1 * y.2 : ℕ) : ℤ) = ((x.2 * y.1 : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this, by
        have := (hbox x hx).2.1
        have h' : (x.1 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h' ⊢; rw [abs_of_nonneg (by positivity)]; rw [pow_succ] at h'; linarith, by
        have := (hbox x hx).2.2.2
        have h' : (x.2 : ℝ) < ((2 ^ (l + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h' ⊢; rw [abs_of_nonneg (by positivity)]; rw [pow_succ] at h'; linarith, by
        have := (hbox y hy).2.1
        have h' : (y.1 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h' ⊢; rw [abs_of_nonneg (by positivity)]; rw [pow_succ] at h'; linarith, by
        have := (hbox y hy).2.2.2
        have h' : (y.2 : ℝ) < ((2 ^ (l + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h' ⊢; rw [abs_of_nonneg (by positivity)]; rw [pow_succ] at h'; linarith⟩
    have hcard : (P.card : ℝ) ≤ rectCount Λ (2 ^ k) (2 ^ l) (2 ^ k) (2 ^ l) := by
      have hinj : Set.InjOn (fun z : ℕ × ℕ => ((z.1 : ℤ), (z.2 : ℤ))) (P : Set (ℕ × ℕ)) := by
        intro z _ w _ h
        simp only [Prod.mk.injEq, Nat.cast_inj] at h
        exact Prod.ext h.1 h.2
      have h1 : P.card = ((P : Set (ℕ × ℕ)).image (fun z : ℕ × ℕ => ((z.1 : ℤ), (z.2 : ℤ)))).ncard := by
        rw [hinj.ncard_image, Set.ncard_coe_finset]
      have h2 : ((P : Set (ℕ × ℕ)).image (fun z : ℕ × ℕ => ((z.1 : ℤ), (z.2 : ℤ)))).ncard ≤
          rectCount Λ (2 ^ k) (2 ^ l) (2 ^ k) (2 ^ l) := by
        refine Set.ncard_le_ncard ?_ (LatAux.Aset_finite Λ _ _ _ _)
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨b1, b2, b3, b4⟩ := hbox z hz
        have c1 : ((2 ^ k : ℕ) : ℝ) ≤ z.1 := by exact_mod_cast b1
        have c2 : (z.1 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast b2
        have c3 : ((2 ^ l : ℕ) : ℝ) ≤ z.2 := by exact_mod_cast b3
        have c4 : (z.2 : ℝ) < ((2 ^ (l + 1) : ℕ) : ℝ) := by exact_mod_cast b4
        push_cast at c1 c2 c3 c4
        rw [pow_succ] at c2 c4
        refine ⟨hmemΛ z hz, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
      rw [h1]; exact_mod_cast h2
    have hinj1 : Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) := by
      intro z hz w hw h
      have hz' := hP z hz
      have hw' := hP w hw
      have e : (z.2 : ZMod (p ^ i)) = (w.2 : ZMod (p ^ i)) := by
        have h1 : (η : ZMod (p ^ i)) * z.2 = η * w.2 := by rw [← hz'.2.2.2.2.1, ← hw'.2.2.2.2.1, h]
        have := congrArg (fun t => (↑η⁻¹ : ZMod (p ^ i)) * t) h1
        simpa [← mul_assoc] using this
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hltQ z hz).2,
        Nat.mod_eq_of_lt (hltQ w hw).2] at e
      exact Prod.ext h e
    have hinj2 : Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) := by
      intro z hz w hw h
      have hz' := hP z hz
      have hw' := hP w hw
      have e : (z.1 : ZMod (p ^ i)) = (w.1 : ZMod (p ^ i)) := by
        rw [hz'.2.2.2.2.1, hw'.2.2.2.2.1, h]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hltQ z hz).1,
        Nat.mod_eq_of_lt (hltQ w hw).1] at e
      exact Prod.ext e h
    set Lk : ℝ := (1 + Real.log (2 * V)) ^ 15
    have hlog2V : 0 ≤ Real.log (2 * V) := Real.log_nonneg (by linarith)
    have hLk : 0 ≤ Lk := by positivity
    have hfour : ∀ m : ℕ, (2 : ℝ) ^ m ≤ V →
        ∑ a ∈ Finset.Icc 1 (2 ^ (m + 1)), ‖lam F a‖ ^ 4 ≤ 2 ^ (m + 1) * Lk := by
      intro m hm
      have h := lam_fourth F ((2 : ℝ) ^ (m + 1)) (one_le_pow₀ (by norm_num))
      have hfl : ⌊(2 : ℝ) ^ (m + 1)⌋₊ = 2 ^ (m + 1) := by
        rw [show (2 : ℝ) ^ (m + 1) = ((2 ^ (m + 1) : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      rw [hfl] at h
      refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 15) (by positivity))
      all_goals try (have := Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m + 1)); linarith)
      · have : (2 : ℝ) ^ (m + 1) ≤ 2 * V := by rw [pow_succ]; linarith
        have := Real.log_le_log (by positivity) this
        linarith
    have hsp := span_piece F P k l hbox hinj1 hinj2 (Clc * ((2 : ℝ) ^ k * 2 ^ l / Q))
      ((hcard.trans hcount).trans (le_of_eq (by rw [hidx]; push_cast; rfl))) Lk hLk
      (hfour k hkV') (hfour l hlV')
    have hsq : Real.sqrt ((2 : ℝ) ^ k * 2 ^ l) ≤ V := by
      rw [Real.sqrt_le_left (by linarith)]
      calc (2 : ℝ) ^ k * 2 ^ l ≤ V * V := mul_le_mul hkV' hlV' (by positivity) (by linarith)
        _ = V ^ 2 := by ring
    have hs0 : 0 < Real.sqrt ((2 : ℝ) ^ k * 2 ^ l) := Real.sqrt_pos.mpr (by positivity)
    have hfin : 2 * (Clc * ((2 : ℝ) ^ k * 2 ^ l / Q)) * Lk / Real.sqrt ((2 : ℝ) ^ k * 2 ^ l) ≤
        2 * Clc * (V / Q) * Lk := by
      have e : 2 * (Clc * ((2 : ℝ) ^ k * 2 ^ l / Q)) * Lk / Real.sqrt ((2 : ℝ) ^ k * 2 ^ l) =
          2 * Clc * (Real.sqrt ((2 : ℝ) ^ k * 2 ^ l) / Q) * Lk := by
        obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt ((2 : ℝ) ^ k * 2 ^ l) := ⟨_, rfl⟩
        have h2 : (2 : ℝ) ^ k * 2 ^ l = t ^ 2 := by rw [ht, Real.sq_sqrt (by positivity)]
        have ht0 : 0 < t := ht ▸ hs0
        rw [← ht, h2]
        field_simp
      rw [e]
      gcongr
    have h0 : 0 ≤ ∑ x ∈ P, f x := Finset.sum_nonneg fun _ _ => hf0 _
    exact Real.le_sqrt_of_sq_le (hsp.trans hfin)
  · -- line case
    push Not at hspan
    refine le_trans ?_ (le_add_of_nonneg_left hB1)
    obtain ⟨x₀, hx₀⟩ := hPne
    set a := x₀.1 / Nat.gcd x₀.1 x₀.2
    set b := x₀.2 / Nat.gcd x₀.1 x₀.2
    obtain ⟨hx1, hx2, -, -, -, -, -, hxab⟩ := hP x₀ hx₀
    have hg : 0 < Nat.gcd x₀.1 x₀.2 := Nat.gcd_pos_of_pos_left _ hx1
    have ha1 : 1 ≤ a := Nat.div_pos (Nat.gcd_le_left _ hx1) hg
    have hb1 : 1 ≤ b := Nat.div_pos (Nat.gcd_le_right _ hx2) hg
    have hT : ∀ y ∈ P, ∃ g : ℕ, 1 ≤ g ∧ y = (g * a, g * b) ∧ (2 : ℝ) ^ k ≤ (g : ℝ) * a ∧
        (g : ℝ) * a ≤ 2 * 2 ^ k := by
      intro y hy
      obtain ⟨hy1, hy2, -⟩ := hP y hy
      have hr := ratio_eq y.1 y.2 x₀.1 x₀.2 hy1 hy2 hx1 hx2 (by
        have := hspan y hy x₀ hx₀; linarith)
      set g := Nat.gcd y.1 y.2
      have hgy : 0 < g := Nat.gcd_pos_of_pos_left _ hy1
      have hr1 : y.1 / g = a := congrArg Prod.fst hr
      have hr2 : y.2 / g = b := congrArg Prod.snd hr
      have e1 : y.1 = g * a := by
        rw [← hr1]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      have e2 : y.2 = g * b := by
        rw [← hr2]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      obtain ⟨b1, b2, -, -⟩ := hbox y hy
      refine ⟨g, hgy, Prod.ext e1 e2, ?_, ?_⟩
      · have : ((2 ^ k : ℕ) : ℝ) ≤ ((g * a : ℕ) : ℝ) := by exact_mod_cast e1 ▸ b1
        push_cast at this; exact this
      · have : ((g * a : ℕ) : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast e1 ▸ b2
        push_cast at this; rw [pow_succ] at this; linarith
    have hlp := line_piece F Cl hCl hline a b ha1 hb1 (2 ^ k) (one_le_pow₀ (by norm_num)) P hT
    refine hlp.trans ?_
    have hdb := div_bound Cd hCd hd a b ha1 hb1 Q hQ0 (lt_of_not_ge hxab)
    have e : Cl * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log 2) /
        Real.sqrt (a * b) = Cl * (1 + Real.log 2) *
          ((a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 / Real.sqrt (a * b)) := by ring
    rw [e]
    calc Cl * (1 + Real.log 2) * ((a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 /
          Real.sqrt (a * b)) ≤ Cl * (1 + Real.log 2) * (Cd ^ 4 * Q ^ (-(9 / 80 : ℝ))) :=
          mul_le_mul_of_nonneg_left hdb (by positivity)
      _ = _ := by ring

lemma sum_le_cover {α β : Type*} (A : Finset α) (D : Finset β) (Pr : β → α → Prop)
    [∀ η, DecidablePred (Pr η)] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (hc : ∀ x ∈ A, ∃ η ∈ D, Pr η x) :
    ∑ x ∈ A, f x ≤ ∑ η ∈ D, ∑ x ∈ A.filter (Pr η), f x := by
  have h1 : ∀ x ∈ A, f x ≤ ∑ η ∈ D, (if Pr η x then f x else 0) := by
    intro x hx
    obtain ⟨η, hη, hP⟩ := hc x hx
    refine le_trans (le_of_eq (if_pos hP).symm) (Finset.single_le_sum (f := fun η =>
      if Pr η x then f x else 0) (fun _ _ => by split_ifs <;> simp [hf]) hη)
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun η _ => (Finset.sum_filter _ _).symm

lemma card_Delta_real (p i : ℕ) [Fact p.Prime] (hi : 1 ≤ i) :
    (((Delta p i : Set (ZMod (p ^ i))ˣ).toFinset.card : ℕ) : ℝ) = (p : ℝ) - 1 := by
  have h := card_Delta p i hi (delta_reduction_bijective p 1 i le_rfl hi)
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
  rw [show Nat.card (Delta p i : Set (ZMod (p ^ i))ˣ) = Nat.card (Delta p i) from rfl, h]
  rw [Nat.cast_sub (Fact.out : p.Prime).one_le]; simp

/-- the pairs with a large reduced ratio -/
lemma large_pairs (p i : ℕ) [hpf : Fact p.Prime] (hi : 1 ≤ i) (S : Finset ℕ) (V : ℝ) (hV : 1 ≤ V)
    (hVQ : V < (p : ℝ) ^ i) (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ V ∧ ¬ p ∣ n)
    (Clc : ℝ) (hLC : ∀ Λ : AddSubgroup (ℤ × ℤ), Λ.FiniteIndex → ∀ y₁ y₂ U₁ U₂ : ℝ,
      0 ≤ U₁ → 0 ≤ U₂ → ((∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
        |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) →
          (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ Clc * (U₁ * U₂ / Λ.index)))
    (hClc : 0 ≤ Clc) (Cl : ℝ) (hCl : 0 ≤ Cl)
    (hline : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)))
    (Cd : ℝ) (hCd : 0 ≤ Cd) (hd : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ (1 / 40 : ℝ)) :
    ∑ nm ∈ (S ×ˢ S).filter (fun nm => (∃ η ∈ Delta p i,
        (nm.1 : ZMod (p ^ i)) = η * (nm.2 : ZMod (p ^ i))) ∧
        ¬ (((nm.1 / Nat.gcd nm.1 nm.2 : ℕ) : ℝ) * ((nm.2 / Nat.gcd nm.1 nm.2 : ℕ) : ℝ) ≤
          ((p : ℝ) ^ i) ^ (1 / 4 : ℝ))),
      ‖lam F nm.1‖ / Real.sqrt nm.1 * (‖lam F nm.2‖ / Real.sqrt nm.2) ≤
      ((p : ℝ) - 1) * ((Nat.log 2 ⌊V⌋₊ + 1 : ℕ) : ℝ) ^ 2 *
        (Real.sqrt (2 * Clc * (V / (p : ℝ) ^ i) * (1 + Real.log (2 * V)) ^ 15) +
          Cl * Cd ^ 4 * (1 + Real.log 2) * ((p : ℝ) ^ i) ^ (-(9 / 80 : ℝ))) := by
  set Rl := (S ×ˢ S).filter (fun nm => (∃ η ∈ Delta p i,
        (nm.1 : ZMod (p ^ i)) = η * (nm.2 : ZMod (p ^ i))) ∧
        ¬ (((nm.1 / Nat.gcd nm.1 nm.2 : ℕ) : ℝ) * ((nm.2 / Nat.gcd nm.1 nm.2 : ℕ) : ℝ) ≤
          ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)))
  set K := Nat.log 2 ⌊V⌋₊
  set B := Real.sqrt (2 * Clc * (V / (p : ℝ) ^ i) * (1 + Real.log (2 * V)) ^ 15) +
          Cl * Cd ^ 4 * (1 + Real.log 2) * ((p : ℝ) ^ i) ^ (-(9 / 80 : ℝ))
  set f : ℕ × ℕ → ℝ := fun x => ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2)
  have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
  set key : ℕ × ℕ → ℕ × ℕ := fun x => (Nat.log 2 x.1, Nat.log 2 x.2)
  have hRl : ∀ x ∈ Rl, (1 ≤ x.1 ∧ (x.1 : ℝ) ≤ V) ∧ (1 ≤ x.2 ∧ (x.2 : ℝ) ≤ V) := by
    intro x hx
    obtain ⟨hx1, -⟩ := Finset.mem_filter.mp hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx1
    exact ⟨⟨(hS _ h1).1, (hS _ h1).2.1⟩, ⟨(hS _ h2).1, (hS _ h2).2.1⟩⟩
  have hmaps : ∀ x ∈ Rl, key x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1) := by
    intro x hx
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := hRl x hx
    have e1 : Nat.log 2 x.1 ≤ K := Nat.log_mono_right (Nat.le_floor h1)
    have e2 : Nat.log 2 x.2 ≤ K := Nat.log_mono_right (Nat.le_floor h2)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le e1),
      Finset.mem_range.mpr (Nat.lt_succ_of_le e2)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set D := (Delta p i : Set (ZMod (p ^ i))ˣ).toFinset
  have hpiece : ∀ kl ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
      ∑ x ∈ Rl.filter (fun x => key x = kl), f x ≤ D.card * B := by
    intro kl _
    refine (sum_le_cover _ D (fun (η : (ZMod (p ^ i))ˣ) x =>
      (x.1 : ZMod (p ^ i)) = η * (x.2 : ZMod (p ^ i))) f hf0 ?_).trans ?_
    · intro x hx
      obtain ⟨η, hη, h⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
      exact ⟨η, Set.mem_toFinset.mpr hη, h⟩
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun η _ => ?_
      refine piece_bound F p i V hV hVQ Clc hLC hClc Cl hCl hline Cd hCd hd η kl.1 kl.2 _ ?_
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx3, hx4⟩ := Finset.mem_filter.mp hx1
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hRl x hx3
      exact ⟨a1, b1, a2, b2, hx2, by rw [← hx4], by rw [← hx4],
        (Finset.mem_filter.mp hx3).2.2⟩
  refine (Finset.sum_le_sum hpiece).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range, card_Delta_real p i hi]
  push_cast; ring

/-- the large-ratio part is bounded under (scale) -/
lemma extra_le (x L c₂ Kr V Q A B : ℝ) (hx : 1 ≤ x) (hL : 1 ≤ L)
    (hxe : x ≤ Real.exp (L / 200)) (hLe : L ≤ Real.exp (L / 200)) (hLc : L ≤ c₂ * x)
    (hc₂ : 0 ≤ c₂) (hK : 0 ≤ Kr) (hKL : Kr ≤ 3 * L) (hV : 1 ≤ V) (hVL : 1 + Real.log (2 * V) ≤ 3 * L)
    (hQ : 0 < Q) (hVQ : V * x ^ 39 ≤ Q) (hQL : Real.exp (L / 2) ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (x - 1) * Kr ^ 2 * (Real.sqrt (2 * A * (V / Q) * (1 + Real.log (2 * V)) ^ 15) +
        B * Q ^ (-(9 / 80 : ℝ))) ≤
      Real.sqrt (2 * 81 * 3 ^ 15 * A * c₂ ^ 19) + 9 * B := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 ≤ x - 1 := by linarith
  have hlog2V : 0 ≤ Real.log (2 * V) := Real.log_nonneg (by linarith)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · -- spanning part
    have hVQ' : V / Q ≤ 1 / x ^ 39 := by
      rw [div_le_div_iff₀ hQ (by positivity)]; linarith
    have hsq : ((x - 1) * Kr ^ 2) ^ 2 * (2 * A * (V / Q) * (1 + Real.log (2 * V)) ^ 15) ≤
        2 * 81 * 3 ^ 15 * A * c₂ ^ 19 := by
      have h1 : ((x - 1) * Kr ^ 2) ^ 2 ≤ x ^ 2 * (81 * L ^ 4) := by
        rw [mul_pow, ← pow_mul]
        refine mul_le_mul (pow_le_pow_left₀ hx1 (by linarith) 2) ?_ (by positivity) (by positivity)
        calc Kr ^ (2 * 2) = Kr ^ 4 := by norm_num
          _ ≤ (3 * L) ^ 4 := pow_le_pow_left₀ hK hKL 4
          _ = 81 * L ^ 4 := by ring
      have h2 : 2 * A * (V / Q) * (1 + Real.log (2 * V)) ^ 15 ≤
          2 * A * (1 / x ^ 39) * (3 * L) ^ 15 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hVQ' (by positivity))
          (pow_le_pow_left₀ (by linarith) hVL 15) (by positivity) (by positivity)
      have h3 : L ^ 19 ≤ c₂ ^ 19 * x ^ 19 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hLc 19
      calc ((x - 1) * Kr ^ 2) ^ 2 * (2 * A * (V / Q) * (1 + Real.log (2 * V)) ^ 15)
          ≤ x ^ 2 * (81 * L ^ 4) * (2 * A * (1 / x ^ 39) * (3 * L) ^ 15) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * 81 * 3 ^ 15 * A * L ^ 19 / x ^ 37 := by field_simp
        _ ≤ 2 * 81 * 3 ^ 15 * A * (c₂ ^ 19 * x ^ 19) / x ^ 37 := by gcongr
        _ = 2 * 81 * 3 ^ 15 * A * c₂ ^ 19 / x ^ 18 := by field_simp
        _ ≤ 2 * 81 * 3 ^ 15 * A * c₂ ^ 19 :=
            div_le_self (by positivity) (one_le_pow₀ hx)
    have hl : (x - 1) * Kr ^ 2 * Real.sqrt (2 * A * (V / Q) * (1 + Real.log (2 * V)) ^ 15) =
        Real.sqrt (((x - 1) * Kr ^ 2) ^ 2 * (2 * A * (V / Q) * (1 + Real.log (2 * V)) ^ 15)) := by
      rw [Real.sqrt_mul (sq_nonneg ((x - 1) * Kr ^ 2)), Real.sqrt_sq (by positivity)]
    rw [hl]
    exact Real.sqrt_le_sqrt hsq
  · -- line part
    have hQe : Q ^ (-(9 / 80 : ℝ)) ≤ Real.exp (-(9 / 160) * L) := by
      calc Q ^ (-(9 / 80 : ℝ)) ≤ Real.exp (L / 2) ^ (-(9 / 80 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hQL (by norm_num)
        _ = Real.exp (-(9 / 160) * L) := by rw [← Real.exp_mul]; ring_nf
    have hxL : x * L ^ 2 ≤ Real.exp (3 * L / 200) := by
      calc x * L ^ 2 ≤ Real.exp (L / 200) * Real.exp (L / 200) ^ 2 :=
            mul_le_mul hxe (pow_le_pow_left₀ (by linarith) hLe 2) (by positivity) (by positivity)
        _ = Real.exp (3 * L / 200) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have hprod : x * L ^ 2 * Q ^ (-(9 / 80 : ℝ)) ≤ 1 := by
      calc x * L ^ 2 * Q ^ (-(9 / 80 : ℝ)) ≤ Real.exp (3 * L / 200) * Real.exp (-(9 / 160) * L) :=
            mul_le_mul hxL hQe (by positivity) (by positivity)
        _ = Real.exp (3 * L / 200 + -(9 / 160) * L) := (Real.exp_add _ _).symm
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hK2 : Kr ^ 2 ≤ 9 * L ^ 2 := by nlinarith
    calc (x - 1) * Kr ^ 2 * (B * Q ^ (-(9 / 80 : ℝ)))
        ≤ x * (9 * L ^ 2) * (B * Q ^ (-(9 / 80 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hK2 (by positivity) (by linarith))
            (by positivity)
      _ = 9 * B * (x * L ^ 2 * Q ^ (-(9 / 80 : ℝ))) := by ring
      _ ≤ 9 * B * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 9 * B := mul_one _

set_option maxHeartbeats 1000000 in
/-- **short-range pair sums**: `A_i ≪ log q` for `S ⊆ [1, q/p^40]`, `i ∈ {j-1, j}` -/
lemma short_pairs (E : WeierstrassCurve ℚ) [E.IsElliptic] (hF : E.IsNewformOf F) (s c₁ c₂ : ℝ)
    (hs : 1 / 3 < s ∧ s < 1) (hc : 0 < c₁ ∧ c₁ ≤ c₂) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → ∀ i : ℕ, j - 1 ≤ i → i ≤ j → ∀ S : Finset ℕ,
        (∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ (p : ℝ) ^ j / (p : ℝ) ^ 40 ∧ ¬ p ∣ n) →
        ∑ n ∈ S, ∑ m ∈ S, ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) *
          (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0) ≤
          K₀ * Real.log ((p : ℝ) ^ j) := by
  obtain ⟨Clc, hLC0⟩ := lattice_count
  obtain ⟨Cl, hline⟩ := line_bound E F hF
  obtain ⟨Ct, Pt, htail⟩ := tail s c₁ c₂ (1 / 2) 1 hs hc ⟨by norm_num, by norm_num⟩
  obtain ⟨Cd, hCd, hd⟩ := TauCeti.exists_pos_card_divisors_le_rpow (ε := 1 / 40) (by norm_num)
  obtain ⟨Nsc, hNsc⟩ := MixG.ev_scale s 0 c₁ 0 (by linarith) (by linarith) hc.1
  set Clc' := max Clc 0
  set Cl' := max Cl 0
  set Ct' := max Ct 0
  set B := Cl' * Cd ^ 4 * (1 + Real.log 2)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hB : 0 ≤ B := by positivity
  set C₅ := Real.sqrt (2 * 81 * 3 ^ 15 * Clc' * c₂ ^ 19)
  refine ⟨2 * Cl' * (1 + 2 * Ct') + C₅ + 9 * B, by positivity, max (max Pt Nsc) 3,
    fun p hpf hP j hj hsc i hi1 hi2 S hS => ?_⟩
  have hpp := hpf.out
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hP
  have hpt : Pt ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
  have hpN : Nsc ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set L := Real.log ((p : ℝ) ^ j)
  obtain ⟨hL1, hxE, -, hLE, -⟩ := hNsc p hpN L hsc.1
  have hq : (p : ℝ) ^ j = Real.exp L := (Real.exp_log (by positivity)).symm
  -- `j ≥ 200`
  have hj200 : 200 ≤ j := by
    have h1 : (p : ℝ) ^ 200 ≤ (p : ℝ) ^ j := by
      rw [hq]
      calc (p : ℝ) ^ 200 ≤ Real.exp (L / 200) ^ 200 := pow_le_pow_left₀ hp0.le hxE 200
        _ = Real.exp L := by rw [← Real.exp_nat_mul]; ring_nf
    exact (pow_le_pow_iff_right₀ hp1).mp h1
  set V : ℝ := (p : ℝ) ^ j / (p : ℝ) ^ 40
  have hVe : V = (p : ℝ) ^ (j - 40) := by
    rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
  have hV1 : 1 ≤ V := by rw [hVe]; exact one_le_pow₀ hp1.le
  have hVq : V ≤ (p : ℝ) ^ j := by
    rw [hVe]; exact pow_le_pow_right₀ hp1.le (by omega)
  have hVp : V * (p : ℝ) ^ 39 ≤ (p : ℝ) ^ i := by
    rw [hVe, ← pow_add]; exact pow_le_pow_right₀ hp1.le (by omega)
  have hVQ : V < (p : ℝ) ^ i := by
    refine lt_of_lt_of_le ?_ hVp
    have : (1 : ℝ) < (p : ℝ) ^ 39 := one_lt_pow₀ hp1 (by norm_num)
    nlinarith
  have hQL : Real.exp (L / 2) ≤ (p : ℝ) ^ i := by
    have h1 : (p : ℝ) ^ (j - 1) ≤ (p : ℝ) ^ i := pow_le_pow_right₀ hp1.le hi1
    refine le_trans ?_ h1
    have h2 : (p : ℝ) ^ (j - 1) * p = Real.exp L := by rw [← hq, ← pow_succ]; congr 1; omega
    have h3 : Real.exp (L / 2) * Real.exp (L / 200) ≤ Real.exp L := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (L / 2) * p ≤ Real.exp L :=
      le_trans (mul_le_mul_of_nonneg_left hxE (Real.exp_pos _).le) h3
    rw [← h2] at h4
    exact le_of_mul_le_mul_right h4 hp0
  have hlogV : Real.log V ≤ L := Real.log_le_log (by linarith) hVq
  have hlogV0 : 0 ≤ Real.log V := Real.log_nonneg hV1
  -- constants
  have hLC : ∀ Λ : AddSubgroup (ℤ × ℤ), Λ.FiniteIndex → ∀ y₁ y₂ U₁ U₂ : ℝ,
      0 ≤ U₁ → 0 ≤ U₂ → ((∃ v ∈ Λ, ∃ w ∈ Λ, v.1 * w.2 - v.2 * w.1 ≠ 0 ∧ |(v.1 : ℝ)| ≤ 2 * U₁ ∧
        |(v.2 : ℝ)| ≤ 2 * U₂ ∧ |(w.1 : ℝ)| ≤ 2 * U₁ ∧ |(w.2 : ℝ)| ≤ 2 * U₂) →
          (rectCount Λ y₁ y₂ U₁ U₂ : ℝ) ≤ Clc' * (U₁ * U₂ / Λ.index)) := by
    intro Λ hΛ y₁ y₂ U₁ U₂ hU₁ hU₂ h
    refine ((hLC0 Λ hΛ y₁ y₂ U₁ U₂ hU₁ hU₂).2 h).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hline' : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ H H' : ℝ, 1 ≤ H → H ≤ H' →
      (∑ l ∈ (Finset.Icc 1 ⌊H'⌋₊).filter (fun l : ℕ => H ≤ (l : ℝ)),
          ‖lam F (a * l) * lam F (b * l)‖ / l) ≤
        Cl' * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)) := by
    intro a b ha hb H H' hH hHH
    refine (hline a b ha hb H H' hH hHH).trans ?_
    have : 0 ≤ (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 * (1 + Real.log (H' / H)) := by
      have : 0 ≤ Real.log (H' / H) :=
        Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
      positivity
    have e : ∀ c : ℝ, c * (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 *
        (1 + Real.log (H' / H)) = c * ((a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 *
        (1 + Real.log (H' / H))) := fun c => by ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  have hQi : (1 / 2 : ℝ) * j ≤ i := by
    have : j ≤ 2 * i := by omega
    have : (j : ℝ) ≤ 2 * i := by exact_mod_cast this
    linarith
  have hij' : (i : ℝ) ≤ 1 * j := by
    have : (i : ℝ) ≤ j := by exact_mod_cast hi2
    linarith
  have ht := htail p hpt j i hsc hQi hij' 1 le_rfl
  have ht' : (∑ ab ∈ (Finset.Icc 1 (p ^ i) ×ˢ Finset.Icc 1 (p ^ i)).filter (fun ab =>
          Nat.Coprime ab.1 ab.2 ∧ IsTame p i ((ab.1 : ℚ) / ab.2) ∧ (1 : ℝ) < (ab.1 * ab.2 : ℝ) ∧
            (ab.1 * ab.2 : ℝ) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)),
        ((ab.1.divisors.card : ℝ) ^ 2 * (ab.2.divisors.card : ℝ) ^ 2 *
          (1 + Real.log (ab.1 * ab.2)) / Real.sqrt (ab.1 * ab.2))) ≤ 2 * Ct' := by
    refine ht.trans ?_
    have hpw : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by norm_num)
    rw [Real.one_rpow]
    have : Ct * (1 + (p : ℝ) ^ (-(1 / 4 : ℝ))) ≤ Ct' * (1 + (p : ℝ) ^ (-(1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    nlinarith [le_max_right Ct 0]
  -- split into small and large reduced ratios
  set f : ℕ × ℕ → ℝ := fun x => ‖lam F x.1‖ / Real.sqrt x.1 * (‖lam F x.2‖ / Real.sqrt x.2)
  set cond : ℕ × ℕ → Prop := fun nm =>
    ∃ η ∈ Delta p i, (nm.1 : ZMod (p ^ i)) = η * (nm.2 : ZMod (p ^ i))
  set r : ℕ × ℕ → Prop := fun nm =>
    ((nm.1 / Nat.gcd nm.1 nm.2 : ℕ) : ℝ) * ((nm.2 / Nat.gcd nm.1 nm.2 : ℕ) : ℝ) ≤
      ((p : ℝ) ^ i) ^ (1 / 4 : ℝ)
  have hL : ∑ n ∈ S, ∑ m ∈ S, ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) *
      (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0) =
      ∑ nm ∈ (S ×ˢ S).filter (fun nm => cond nm ∧ r nm), f nm +
        ∑ nm ∈ (S ×ˢ S).filter (fun nm => cond nm ∧ ¬ r nm), f nm := by
    rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun nm _ => ?_
    simp only [f, cond]
    split_ifs <;> simp
  rw [hL]
  have hS' : ∀ n ∈ S, (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ V ∧ ¬ p ∣ n := fun n hn =>
    ⟨by exact_mod_cast (hS n hn).1, (hS n hn).2.1, (hS n hn).2.2⟩
  have hsmall := MixU.pair_bound_small F p i S 1 V le_rfl hV1 hS' hVQ.le Cl' hline' (2 * Ct') ht'
  have hlarge := large_pairs F p i (by omega) S V hV1 hVQ hS Clc' hLC (le_max_right _ _) Cl'
    (le_max_right _ _) hline' Cd hCd.le hd
  -- the large part via `extra_le`
  set K := Nat.log 2 ⌊V⌋₊
  have hKL : ((K + 1 : ℕ) : ℝ) ≤ 3 * L := by
    have h2K : ((2 ^ K : ℕ) : ℝ) ≤ V := by
      have : 2 ^ K ≤ ⌊V⌋₊ := Nat.pow_log_le_self 2 (by
        have : 1 ≤ ⌊V⌋₊ := Nat.le_floor (by exact_mod_cast hV1)
        omega)
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
    push_cast at h2K
    have hlog : (K : ℝ) * Real.log 2 ≤ L := by
      rw [← Real.log_pow]; exact (Real.log_le_log (by positivity) h2K).trans hlogV
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    push_cast
    nlinarith
  have hVL : 1 + Real.log (2 * V) ≤ 3 * L := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_two_lt_d9
    linarith
  have hLc : L ≤ c₂ * p := by
    refine hsc.2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    calc (p : ℝ) ^ s ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1.le hs.2.le
      _ = p := Real.rpow_one _
  have hex := extra_le (p : ℝ) L c₂ ((K + 1 : ℕ) : ℝ) V ((p : ℝ) ^ i) Clc' B hp1.le hL1 hxE hLE hLc
    (by linarith) (Nat.cast_nonneg _) hKL hV1 hVL (by positivity) hVp hQL (le_max_right _ _) hB
  have hlarge' : ∑ nm ∈ (S ×ˢ S).filter (fun nm => cond nm ∧ ¬ r nm), f nm ≤ C₅ + 9 * B := by
    refine hlarge.trans (le_of_eq_of_le ?_ hex)
    simp only [B]
  have hsmall' : ∑ nm ∈ (S ×ˢ S).filter (fun nm => cond nm ∧ r nm), f nm ≤
      2 * Cl' * (1 + 2 * Ct') * L := by
    refine hsmall.trans ?_
    rw [div_one]
    have : 1 + Real.log V ≤ 2 * L := by linarith
    have h0 : 0 ≤ Cl' * (1 + 2 * Ct') := by positivity
    nlinarith
  have hC5 : 0 ≤ C₅ := Real.sqrt_nonneg _
  have h0 : 0 ≤ C₅ + 9 * B := by positivity
  have h1 := mul_le_mul_of_nonneg_left hL1 h0
  calc _ ≤ 2 * Cl' * (1 + 2 * Ct') * L + (C₅ + 9 * B) := add_le_add hsmall' hlarge'
    _ ≤ 2 * Cl' * (1 + 2 * Ct') * L + (C₅ + 9 * B) * L := by linarith
    _ = _ := by ring

/-- the mean square over `𝒳` from the pair sums at levels `j` and `j - 1` -/
lemma moment_of_pairs (p j : ℕ) [hpf : Fact p.Prime] (hp3 : 3 ≤ p) (hj : 2 ≤ j) (S : Finset ℕ)
    (hS : ∀ n ∈ S, ¬ p ∣ n) (ω : ℕ → ℂ) (hω : ∀ n, ‖ω n‖ ≤ 1) (Bd : ℝ) (hBd : 0 ≤ Bd)
    (hA : ∀ i : ℕ, j - 1 ≤ i → i ≤ j →
      ∑ n ∈ S, ∑ m ∈ S, ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) *
        (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0) ≤ Bd) :
    (∑ χ ∈ Xchars p j, ‖∑ n ∈ S, lam F n / Real.sqrt n * ω n * χ (n : ZMod (p ^ j))‖ ^ 2) /
      (Xchars p j).card ≤ 3 * Bd := by
  have hpp := hpf.out
  have hp2 : p ≠ 2 := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hx : ∀ n, ‖lam F n / Real.sqrt n * ω n‖ ≤ ‖lam F n‖ / Real.sqrt n := fun n => by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) (hω n)
  have hexp := MixU.ms_expand p j hp2 hj S hS (fun n => lam F n / Real.sqrt n * ω n)
  have hcard : ((Xchars p j).card : ℝ) = (p : ℝ) ^ (j - 2) * (p - 1) := by
    rw [(Xchars_facts p hp2 j hj).1]; push_cast [Nat.cast_sub hpp.one_le]; ring
  have hX0 : (0 : ℝ) < (p : ℝ) ^ (j - 2) * (p - 1) := by
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  rw [hcard, div_le_iff₀ hX0]
  refine hexp.trans ?_
  set A : ℕ → ℝ := fun i => ∑ n ∈ S, ∑ m ∈ S, ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) *
        (if ∃ η ∈ Delta p i, (n : ZMod (p ^ i)) = η * (m : ZMod (p ^ i)) then 1 else 0)
  have hpow : (p : ℝ) ^ (j - 1) = p * (p : ℝ) ^ (j - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hstep : ∑ n ∈ S, ∑ m ∈ S, ‖lam F n / Real.sqrt n * ω n‖ * ‖lam F m / Real.sqrt m * ω m‖ *
      ((if MixU.uN p j n * (MixU.uN p j m)⁻¹ ∈ Delta p j then (p : ℝ) ^ (j - 1) else 0) +
        (if MixU.uN p j n * (MixU.uN p j m)⁻¹ ∈ FourierAux.Hj p j then (p : ℝ) ^ (j - 2) else 0)) ≤
      (p : ℝ) ^ (j - 1) * A j + (p : ℝ) ^ (j - 2) * A (j - 1) := by
    simp only [A, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => ?_
    have hn' := hS n hn
    have hm' := hS m hm
    have hxx : ‖lam F n / Real.sqrt n * ω n‖ * ‖lam F m / Real.sqrt m * ω m‖ ≤
        ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) :=
      mul_le_mul (hx n) (hx m) (norm_nonneg _) (by positivity)
    have h0 : 0 ≤ ‖lam F n / Real.sqrt n * ω n‖ * ‖lam F m / Real.sqrt m * ω m‖ := by positivity
    have h0' : 0 ≤ ‖lam F n‖ / Real.sqrt n * (‖lam F m‖ / Real.sqrt m) := by positivity
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ (j - 1) := by positivity
    have hp0' : (0 : ℝ) ≤ (p : ℝ) ^ (j - 2) := by positivity
    rw [mul_add]
    refine add_le_add ?_ ?_
    · split_ifs with h1 h2 h2
      · nlinarith
      · exact absurd (MixU.cond_Delta p j n m hn' hm' h1) h2
      · simp; positivity
      · simp
    · split_ifs with h1 h2 h2
      · nlinarith
      · exact absurd (MixU.cond_Hj p j n m hn' hm' h1) h2
      · simp; positivity
      · simp
  refine hstep.trans ?_
  have hAj := hA j (by omega) le_rfl
  have hAj1 := hA (j - 1) le_rfl (by omega)
  rw [hpow]
  have hq0 : (0 : ℝ) ≤ (p : ℝ) ^ (j - 2) := by positivity
  have : (p : ℝ) * (p : ℝ) ^ (j - 2) * A j + (p : ℝ) ^ (j - 2) * A (j - 1) ≤
      (p : ℝ) ^ (j - 2) * (p * Bd + Bd) := by
    have := mul_le_mul_of_nonneg_left hAj (show (0 : ℝ) ≤ p * (p : ℝ) ^ (j - 2) by positivity)
    have := mul_le_mul_of_nonneg_left hAj1 hq0
    nlinarith
  refine this.trans ?_
  have hp' : (p : ℝ) + 1 ≤ 3 * (p - 1) := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hp' (mul_nonneg hq0 hBd)]

/-- **Lemma 1, short blocks**: the mean square over `𝒳` of `Σ_n λ(n) n^{-1/2} w(n) χ(n)` with
weights in `[0, 1]` supported on `n ≤ q/p^40` is `O(log q)` -/
theorem short_bound (E : WeierstrassCurve ℚ) [E.IsElliptic] (hF : E.IsNewformOf F) (s c₁ c₂ : ℝ)
    (hs : 1 / 3 < s ∧ s < 1) (hc : 0 < c₁ ∧ c₁ ≤ c₂) :
    ∃ C : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n ∧ w n ≤ 1) →
      (∀ n : ℕ, (p : ℝ) ^ j / (p : ℝ) ^ 40 < n → w n = 0) →
      (∑ χ ∈ Xchars p j, ‖∑' n : ℕ, lam F n / Real.sqrt n * (w n : ℂ) * χ n‖ ^ 2) /
        (Xchars p j).card ≤ C * Real.log ((p : ℝ) ^ j) := by
  obtain ⟨K₀, hK₀, P₀, hsp⟩ := short_pairs F E hF s c₁ c₂ hs hc
  refine ⟨3 * K₀, max P₀ 3, fun p hpf hP j hj hsc w hw hw0 => ?_⟩
  have hpp := hpf.out
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hP
  have hp0 : P₀ ≤ p := le_trans (le_max_left _ _) hP
  set V : ℝ := (p : ℝ) ^ j / (p : ℝ) ^ 40
  have hV0 : 0 ≤ V := by positivity
  set S := (Finset.Icc 1 ⌊V⌋₊).filter (fun n => ¬ p ∣ n)
  have hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ V ∧ ¬ p ∣ n := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
    obtain ⟨a, b⟩ := Finset.mem_Icc.mp h1
    exact ⟨a, (Nat.cast_le.mpr b).trans (Nat.floor_le hV0), h2⟩
  have hsum : ∀ χ ∈ Xchars p j, ∑' n : ℕ, lam F n / Real.sqrt n * (w n : ℂ) * χ n =
      ∑ n ∈ S, lam F n / Real.sqrt n * (w n : ℂ) * χ (n : ZMod (p ^ j)) := by
    intro χ _
    refine tsum_eq_sum fun n hn => ?_
    by_cases h0 : n = 0
    · subst h0; simp
    by_cases hV : (n : ℝ) ≤ V
    · have hpn : p ∣ n := by
        by_contra hpn
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hV⟩, hpn⟩)
      have hnu : ¬ IsUnit (n : ZMod (p ^ j)) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        have h2 : Nat.Coprime p (p ^ j) := Nat.Coprime.coprime_dvd_left hpn hc
        exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h2 (dvd_pow_self p (by omega)))
      rw [MulChar.map_nonunit χ hnu, mul_zero]
    · rw [hw0 n (lt_of_not_ge hV)]; simp
  have hω : ∀ n, ‖(w n : ℂ)‖ ≤ 1 := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw n).1]; exact (hw n).2
  have hlogq : 0 ≤ Real.log ((p : ℝ) ^ j) :=
    Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hpp.one_lt.le))
  have hmom := moment_of_pairs F p j hp3 hj S (fun n hn => (hS n hn).2.2) (fun n => (w n : ℂ)) hω
    (K₀ * Real.log ((p : ℝ) ^ j)) (by positivity)
    (fun i hi1 hi2 => hsp p hp0 j hj hsc i hi1 hi2 S hS)
  rw [Finset.sum_congr rfl fun χ hχ => by rw [hsum χ hχ]]
  refine hmom.trans (le_of_eq ?_)
  ring

end SB

/-- **Lemma 1** (`upper`), (amplify): if `𝒜 ⊆ Δ` consists of `m ≥ 1` roots with rational
representatives of height `≤ q^{1/100}` modulo `q`, then `M(q) ≪ log q + (p/m)(1 + log p)²`
(under (scale), constants depending on `E, s, c₁, c₂`). -/
theorem lemma1_amplify (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (s c₁ c₂ : ℝ) (hs : 1 / 3 < s ∧ s < 1)
    (hc : 0 < c₁ ∧ c₁ ≤ c₂) :
    ∃ C : ℝ, ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → ∀ 𝒜 : Finset (ZMod (p ^ j))ˣ, 𝒜.Nonempty →
        (∀ ξ ∈ 𝒜, ξ ∈ Delta p j ∧ HasRepOfHeight p j ξ (((p : ℝ) ^ j) ^ (1 / 100 : ℝ))) →
        secondMoment F p j ≤
          C * (Real.log ((p : ℝ) ^ j) + p / 𝒜.card * (1 + Real.log p) ^ 2) := by
  sorry

/-- **Lemma 1** (`upper`), second assertion: "`9/10` is admissible" (for every set of primes and
either parity). -/
theorem lemma1_admissible (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (P : Set ℕ) (e : ℕ) (he : e < 2) :
    IsAdmissible F P e (9 / 10) := by
  sorry


namespace DescentAux
open RankAux AsymAux RepAux
open scoped Pointwise


/-- **D1** (§6, first display): Lemmas 2 and 4 give `R₀ ≫ p^{1/3}` at an admissible scale. -/
lemma R0_lower (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (hF : E.IsNewformOf F) (D : ℕ) (hD : 0 < D)
    (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n)
    (s β c₁ c₂ C₀ : ℝ) (hs : 1 / 3 < s ∧ s < 1) (hβ : 0 < β ∧ β < s) (hδ : 3 * s - 1 < 2 * β)
    (hc : 0 < c₁ ∧ c₁ ≤ c₂) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → ∀ j : ℕ, 2 ≤ j →
      InScale s c₁ c₂ p j → secondMoment F p j ≤ C₀ * Real.log ((p : ℝ) ^ j) →
        GapProperty E F D p j → c * (p : ℝ) ^ (1 / 3 : ℝ) ≤ R0 p j β := by
  set δ := 1 + 2 * β - 3 * s with hδdef
  have hδ0 : 0 < δ := by linarith
  set ε := δ / 2
  have hε0 : 0 < ε := by positivity
  obtain ⟨c₂', hc₂', P₁, h2⟩ := lemma2_lower E F hF D hD hDint s β c₁ c₂ C₀ hs hβ hc cutW
    isCutoff_cutW
  obtain ⟨C, P₂, h4⟩ := lemma4_up4 E F hF s β c₁ c₂ ε hs hβ hc hε0 cutW isCutoff_cutW
  set C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set a := c₂' / c₂ ^ 3
  have hc₂ : 0 < c₂ := hc.1.trans_le hc.2
  have ha : 0 < a := by positivity
  obtain ⟨P₃, h3⟩ := ev_nat ((ev_rpow_ge ε (2 * C' / a) hε0).and (Filter.eventually_ge_atTop 1))
  refine ⟨(a / (2 * C')) ^ (1 / 3 : ℝ), by positivity, max (max P₁ P₂) P₃, ?_⟩
  intro p _ hp j hj hsc hM hgap
  have hp1 : P₁ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hp2 : P₂ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hp3 : P₃ ≤ p := le_trans (le_max_right _ _) hp
  obtain ⟨hpε, hpge⟩ := h3 p hp3
  have hx : (0 : ℝ) < p := by linarith
  have lo := h2 p hp1 j hj hsc hM hgap
  have up := h4 p hp2 j hj hsc
  rw [log_Zpar] at lo up
  set x : ℝ := (p : ℝ)
  set u := x ^ β
  set v := x ^ s
  set L := Real.log ((p : ℝ) ^ j)
  set J := fourthMoment F cutW p j β
  set R : ℝ := (R0 p j β : ℝ)
  have hR : 0 ≤ R := by positivity
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hL : 0 < L := lt_of_lt_of_le (mul_pos hc.1 (by positivity)) hsc.1
  have hLv : L ^ 3 ≤ c₂ ^ 3 * v ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hL.le hsc.2 3
  -- `J ≤ C' (x^{2+ε} + x R³) u²`
  have up' : J ≤ C' * (x ^ (2 + ε) + x * R ^ 3) * u ^ 2 := by
    refine up.trans ?_
    gcongr
    exact le_max_left _ _
  -- `a x³ u⁴ / v³ ≤ J`
  have lo' : a * x ^ 3 * u ^ 4 / v ^ 3 ≤ J := by
    refine le_trans ?_ lo
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : c₂' * x ^ 3 * u ^ 4 * L ^ 3 ≤ c₂' * x ^ 3 * u ^ 4 * (c₂ ^ 3 * v ^ 3) :=
      mul_le_mul_of_nonneg_left hLv (by positivity)
    simp only [a]
    field_simp
    linarith
  -- exponent bookkeeping: `x² u² / v³ = x^{1+δ}` and `x^{2+ε} = x^{1+ε} x`
  have e1 : x ^ 2 * u ^ 2 / v ^ 3 = x ^ (1 + δ) := by
    simp only [u, v]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (x ^ β), ← Real.rpow_natCast (x ^ s),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx, ← Real.rpow_sub hx]
    congr 1; push_cast; ring
  have e2 : x ^ (1 + δ) = x ^ (1 + ε) * x ^ ε := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have e3 : x ^ (2 + ε) = x ^ (1 + ε) * x := by
    rw [show (2 : ℝ) + ε = (1 + ε) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
  have hx1ε : 0 < x ^ (1 + ε) := by positivity
  -- combine
  have key : a * x * (x ^ (1 + ε) * x ^ ε) ≤ C' * (x ^ (1 + ε) * x + x * R ^ 3) := by
    have h := lo'.trans up'
    rw [← e3]
    have h' : a * x * (x ^ 2 * u ^ 2 / v ^ 3) * u ^ 2 ≤ C' * (x ^ (2 + ε) + x * R ^ 3) * u ^ 2 := by
      convert h using 1; field_simp
    rw [e1, e2] at h'
    exact le_of_mul_le_mul_right h' (by positivity)
  have hε' : 2 * C' / a ≤ x ^ ε := hpε
  have hε'' : 2 * C' ≤ a * x ^ ε := by rw [div_le_iff₀ ha] at hε'; linarith
  -- `C' x^{1+ε} x ≤ (a/2) x x^{1+ε} x^ε`
  have hR3 : a / (2 * C') * x ≤ R ^ 3 := by
    have h5 : C' * (x ^ (1 + ε) * x) ≤ a * x * (x ^ (1 + ε) * x ^ ε) / 2 := by
      have := mul_le_mul_of_nonneg_left hε'' (show 0 ≤ x * x ^ (1 + ε) by positivity)
      nlinarith
    have h6 : a * x * (x ^ (1 + ε) * x ^ ε) / 2 ≤ C' * x * R ^ 3 := by nlinarith
    have h7 : a * x * x ≤ a * x * (x ^ (1 + ε) * x ^ ε) := by
      have : x ≤ x ^ (1 + ε) * x ^ ε := by
        rw [← Real.rpow_add hx]
        calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
          _ ≤ x ^ (1 + ε + ε) := Real.rpow_le_rpow_of_exponent_le hpge (by linarith)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- cube root
  have hR' : (a / (2 * C') * x) ^ (1 / 3 : ℝ) ≤ R := by
    calc (a / (2 * C') * x) ^ (1 / 3 : ℝ) ≤ (R ^ 3) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hR3 (by norm_num)
      _ = R := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR]; norm_num
  rwa [Real.mul_rpow (by positivity) hx.le] at hR'

set_option maxHeartbeats 1000000 in
/-- **D3** (§6, descent step): if `s` is admissible and `(3s-1)/2 < β < s'`, `β < 2s' - 2/3`,
`1/3 < s' < s`, then `s'` is admissible. -/
lemma descent_step (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M] (F : Newform M 2)
    (hF : E.IsNewformOf F) (D : ℕ) (hD : 0 < D)
    (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n) (P : Set ℕ) (e : ℕ) (he : e < 2)
    (hgapP : ∃ N : ℕ, ∀ p ∈ P, ∀ [Fact p.Prime], N ≤ p → ∀ j : ℕ, 2 ≤ j → j % 2 = e →
      GapProperty E F D p j)
    (s s' β : ℝ) (hsA : IsAdmissible F P e s) (hβ1 : 3 * s - 1 < 2 * β) (hβs : β < s')
    (hβ2 : β < 2 * s' - 2 / 3) (hs's : s' < s) (hs'1 : 1 / 3 < s') :
    IsAdmissible F P e s' := by
  obtain ⟨hs1, hs2, c₁, c₂, C₀, hc₁, hc₁₂, hC₀, P₀, hadm⟩ := hsA
  have hβ0 : 0 < β := by linarith
  obtain ⟨c, hc, P₁, hR0⟩ := R0_lower E F hF D hD hDint s β c₁ c₂ C₀ ⟨hs1, hs2⟩
    ⟨hβ0, by linarith⟩ hβ1 ⟨hc₁, hc₁₂⟩
  obtain ⟨C₁, P₂, hamp⟩ := lemma1_amplify E F hF s' 1 3 ⟨hs'1, by linarith⟩ ⟨one_pos, by norm_num⟩
  obtain ⟨N, hN⟩ := hgapP
  -- the asymptotic conditions
  have hev := (Filter.eventually_ge_atTop (7 : ℝ)).and <|
    (ev_log_sq s' (3 / 2) (by linarith)).and <|
    (ev_rpow_ge (s - s') (4 / c₁) (by linarith)).and <|
    (ev_log_sq s (14 / c₁) (by linarith)).and <|
    (ev_rpow_ge (s' - β) 800 (by linarith)).and <|
    (ev_rpow_ge β (Real.log 6) hβ0).and <|
    (ev_rpow_ge (1 / 3) (4 / c) (by norm_num)).and <|
    (ev_log_sq (2 * s' - 2 / 3 - β) (3200 / c) (by linarith))
  obtain ⟨P₃, h3⟩ := ev_nat hev
  refine ⟨hs'1, by linarith, 1, 3, 2 * max C₁ 1, one_pos, by norm_num, by positivity,
    max (max (max P₀ P₁) (max P₂ N)) P₃, ?_⟩
  intro p hpP _ hp
  have hp0 : P₀ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hp)
  have hp1 : P₁ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hp)
  have hp2 : P₂ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hp)
  have hpN : N ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hp)
  have hp3 : P₃ ≤ p := le_trans (le_max_right _ _) hp
  obtain ⟨hx7, hA2, hA3a, hA3b, hA5a, hA5b, hA6, hA7⟩ := h3 p hp3
  set x : ℝ := (p : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hp2' : p ≠ 2 := by
    intro h; rw [hxdef, h] at hx7; norm_num at hx7
  set lg := Real.log x with hlgdef
  have hlg : 0 < lg := Real.log_pos hx1
  -- the admissible level `j`
  obtain ⟨j, hj2, hje, hsc, hM⟩ := hadm p hpP hp0
  have hgap := hN p hpP hpN j hj2 hje
  have hR := hR0 p hp1 j hj2 hsc hM hgap
  have hlogq : Real.log ((p : ℝ) ^ j) = j * lg := by rw [Real.log_pow]
  -- the lower level `j'`
  set y := x ^ s' / (2 * lg)
  have hy : 0 < y := by positivity
  set j' := 2 * ⌈y⌉₊ + e
  have hj'lg : Real.log ((p : ℝ) ^ j') = j' * lg := by rw [Real.log_pow]
  have hceil1 : y ≤ ⌈y⌉₊ := Nat.le_ceil y
  have hceil2 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy.le
  have hceil0 : 1 ≤ ⌈y⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hj'2 : 2 ≤ j' := by omega
  have hj'e : j' % 2 = e := by omega
  have he' : (e : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp he
  have hj'R : (j' : ℝ) = 2 * ⌈y⌉₊ + e := by simp [j']
  have hylam : y * (2 * lg) = x ^ s' := by simp only [y]; field_simp
  have hlo' : x ^ s' ≤ j' * lg := by
    rw [hj'R]; nlinarith [(by positivity : (0:ℝ) ≤ e)]
  have hloglg : lg ≤ (1 + lg) ^ 2 := by nlinarith
  have hhi' : j' * lg ≤ 3 * x ^ s' := by
    rw [hj'R]
    have : (2 * ⌈y⌉₊ + e) * lg ≤ (2 * (y + 1) + 1) * lg := by
      apply mul_le_mul_of_nonneg_right _ hlg.le; linarith
    nlinarith
  have hsc' : InScale s' 1 3 p j' := by
    refine ⟨?_, ?_⟩ <;> rw [hj'lg]
    · linarith
    · linarith
  -- `j' ≤ j / 2`
  have hjlg : c₁ * x ^ s ≤ j * lg := by rw [← hlogq]; exact hsc.1
  have hxs : x ^ s' * x ^ (s - s') = x ^ s := by rw [← Real.rpow_add hx0]; ring_nf
  have hA3a' : 4 * x ^ s' ≤ c₁ * x ^ s := by
    rw [← hxs]
    have := mul_le_mul_of_nonneg_left hA3a (show 0 ≤ c₁ * x ^ s' by positivity)
    have e1 : c₁ * x ^ s' * (4 / c₁) = 4 * x ^ s' := by field_simp
    linarith
  have hA3b' : 7 * lg ≤ c₁ / 2 * x ^ s := by
    have e1 : 14 / c₁ * (1 + lg) ^ 2 * (c₁ / 2) = 7 * (1 + lg) ^ 2 := by field_simp; ring
    have h1 := mul_le_mul_of_nonneg_right hA3b (show 0 ≤ c₁ / 2 by positivity)
    rw [e1] at h1
    linarith [hloglg]
  have hjj' : 2 * j' + 1 ≤ j := by
    have h1 : ((2 * j' + 1 : ℕ) : ℝ) * lg ≤ (j : ℝ) * lg := by
      push_cast; rw [hj'R]
      have : (2 * (2 * ⌈y⌉₊ + e) + 1) * lg ≤ (4 * (y + 1) + 3) * lg := by
        apply mul_le_mul_of_nonneg_right _ hlg.le; linarith
      nlinarith
    have := le_of_mul_le_mul_right h1 hlg
    exact_mod_cast this
  have hii : j' ≤ j / 2 := by omega
  -- `H` and `k`
  set H := 6 * Zpar p β ^ 3
  have hH1 : 1 ≤ H := by
    have : 1 ≤ Zpar p β := Real.one_le_exp (by positivity)
    nlinarith [one_le_pow₀ (n := 3) this]
  have hlogH : Real.log H = Real.log 6 + 3 * x ^ β := by
    simp only [H, Zpar]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]; push_cast; ring
  have hlogH4 : Real.log H ≤ 4 * x ^ β := by rw [hlogH]; linarith
  have hlogHpos : 0 < Real.log H := by rw [hlogH]; positivity
  set z := (j' * lg) / (100 * Real.log H)
  have hxβ : x ^ β * x ^ (s' - β) = x ^ s' := by rw [← Real.rpow_add hx0]; ring_nf
  have hz2 : 2 ≤ z := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hA5a (show 0 ≤ x ^ β by positivity)]
  set k := ⌊z⌋₊
  have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hkz : (k : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hkz' : z / 2 ≤ k := by have := Nat.lt_floor_add_one z; linarith
  have hHk : H ^ k ≤ ((p : ℝ) ^ j') ^ (1 / 100 : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity), hj'lg, ← Real.exp_log (by linarith : (0:ℝ) < H),
      ← Real.exp_nat_mul, Real.exp_le_exp]
    have : (k : ℝ) * Real.log H ≤ z * Real.log H := mul_le_mul_of_nonneg_right hkz hlogHpos.le
    have e1 : z * Real.log H = j' * lg * (1 / 100) := by simp only [z]; field_simp
    linarith
  have hQ : 4 < (p : ℝ) ^ j' := by
    calc (4 : ℝ) < x ^ 1 := by rw [pow_one]; linarith
      _ ≤ (p : ℝ) ^ j' := pow_le_pow_right₀ hx1.le (by omega)
  -- the amplification set
  obtain ⟨𝒜, h𝒜, hcard⟩ := amplify_set hp2' (j / 2) j' hii H hH1 k hk1 hHk hQ
    ((Finset.univ.filter (fun η : (ZMod (p ^ (j / 2)))ˣ =>
      η ∈ Delta p (j / 2) ∧ HasRepOfHeight p (j / 2) η (6 * Zpar p β ^ 3))))
    (fun η hη => (Finset.mem_filter.mp hη).2)
  have hRdef : ((Finset.univ.filter (fun η : (ZMod (p ^ (j / 2)))ˣ =>
      η ∈ Delta p (j / 2) ∧ HasRepOfHeight p (j / 2) η (6 * Zpar p β ^ 3))).card : ℝ) =
      (R0 p j β : ℝ) := rfl
  rw [hRdef] at hcard
  set R := (R0 p j β : ℝ)
  have hR4 : 4 ≤ R := by
    have : 4 / c ≤ x ^ (1 / 3 : ℝ) := hA6
    rw [div_le_iff₀ hc] at this; linarith
  -- `|𝒜| ≥ c x^{1/3} x^{s'} / (3200 x^β)`
  have hk' : x ^ s' / (800 * x ^ β) ≤ k := by
    refine le_trans ?_ hkz'
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    simp only [z]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hlogH4 (show 0 ≤ x ^ s' * 2 by positivity)
    nlinarith
  have hcardA : c * x ^ (1 / 3 : ℝ) * (x ^ s' / (800 * x ^ β)) / 4 ≤ (𝒜.card : ℝ) := by
    have h1 : (k : ℝ) * R / 4 ≤ k * (R / 2 - 1) := by
      have : R / 4 ≤ R / 2 - 1 := by linarith
      nlinarith [(by positivity : (0 : ℝ) ≤ k)]
    have h2 : c * x ^ (1 / 3 : ℝ) * (x ^ s' / (800 * x ^ β)) ≤ R * k :=
      mul_le_mul hR hk' (by positivity) (by positivity)
    linarith
  have hApos : (0 : ℝ) < 𝒜.card := lt_of_lt_of_le (by positivity) hcardA
  have h𝒜ne : 𝒜.Nonempty := Finset.card_pos.mp (by exact_mod_cast hApos)
  have hMbound := hamp p hp2 j' hj'2 hsc' 𝒜 h𝒜ne h𝒜
  refine ⟨j', hj'2, hj'e, hsc', ?_⟩
  rw [hj'lg] at hMbound ⊢
  -- `x / |𝒜| (1 + log x)² ≤ j' lg`
  have hsmall : x / 𝒜.card * (1 + lg) ^ 2 ≤ j' * lg := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hApos]
    have hA7' : (1 + lg) ^ 2 ≤ c / 3200 * x ^ (2 * s' - 2 / 3 - β) := by
      have h := hA7
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      linarith
    have hpow : x * x ^ (2 * s' - 2 / 3 - β) * x ^ β = x ^ s' * x ^ (1 / 3 : ℝ) * x ^ s' := by
      rw [show x * x ^ (2 * s' - 2 / 3 - β) * x ^ β =
          x ^ (1 : ℝ) * x ^ (2 * s' - 2 / 3 - β) * x ^ β by rw [Real.rpow_one]]
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      ring_nf
    have eR : x ^ s' * (c * x ^ (1 / 3 : ℝ) * (x ^ s' / (800 * x ^ β)) / 4) =
        c / 3200 * (x * x ^ (2 * s' - 2 / 3 - β)) := by
      rw [eq_div_of_mul_eq (by positivity) hpow]
      field_simp
      ring
    have step : x * (1 + lg) ^ 2 ≤ x ^ s' * (c * x ^ (1 / 3 : ℝ) * (x ^ s' / (800 * x ^ β)) / 4) := by
      rw [eR]
      have := mul_le_mul_of_nonneg_left hA7' hx0.le
      linarith
    calc x * (1 + lg) ^ 2 ≤ x ^ s' * (c * x ^ (1 / 3 : ℝ) * (x ^ s' / (800 * x ^ β)) / 4) := step
      _ ≤ j' * lg * 𝒜.card := mul_le_mul hlo' hcardA (by positivity) (by positivity)
  calc secondMoment F p j' ≤ C₁ * (j' * lg + x / 𝒜.card * (1 + lg) ^ 2) := hMbound
    _ ≤ max C₁ 1 * (j' * lg + x / 𝒜.card * (1 + lg) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C₁ 1 * (j' * lg + j' * lg) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * max C₁ 1 * (j' * lg) := by ring

/-- **D4** (§6, infimum): admissible exponents exist arbitrarily close to `1/3`. -/
lemma exists_small_admissible (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (D : ℕ) (hD : 0 < D)
    (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n) (P : Set ℕ) (e : ℕ) (he : e < 2)
    (hgapP : ∃ N : ℕ, ∀ p ∈ P, ∀ [Fact p.Prime], N ≤ p → ∀ j : ℕ, 2 ≤ j → j % 2 = e →
      GapProperty E F D p j) (t : ℝ) (ht : 1 / 3 < t) :
    ∃ s, IsAdmissible F P e s ∧ s < t := by
  set A := {s : ℝ | IsAdmissible F P e s}
  have h910 : (9 / 10 : ℝ) ∈ A := lemma1_admissible E F hF P e he
  have hne : A.Nonempty := ⟨_, h910⟩
  have hbdd : BddBelow A := ⟨1 / 3, fun s hs => hs.1.le⟩
  set σ := sInf A
  have hσ1 : σ ≤ 9 / 10 := csInf_le hbdd h910
  have hσ : σ ≤ 1 / 3 := by
    by_contra h
    push Not at h
    set hi := min σ (2 * σ - 2 / 3)
    set β := ((3 * σ - 1) / 2 + hi) / 2 with hβdef
    have hhi1 : hi ≤ σ := min_le_left _ _
    have hhi2 : hi ≤ 2 * σ - 2 / 3 := min_le_right _ _
    have hlo : (3 * σ - 1) / 2 < hi := lt_min (by linarith) (by linarith)
    have hβlo : (3 * σ - 1) / 2 < β := by rw [hβdef]; linarith
    have hβhi : β < hi := by rw [hβdef]; linarith
    obtain ⟨s, hsA, hst⟩ := exists_lt_of_csInf_lt hne (show σ < (2 * β + 1) / 3 by linarith)
    have hσs : σ ≤ s := csInf_le hbdd hsA
    set m := max (max (1 / 3) β) (β / 2 + 1 / 3)
    have hm : m < σ := max_lt (max_lt h (by linarith)) (by linarith)
    set s' := (m + σ) / 2 with hs'def
    have hm1 : 1 / 3 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hm2 : β ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have hm3 : β / 2 + 1 / 3 ≤ m := le_max_right _ _
    have hs'1 : m < s' := by rw [hs'def]; linarith
    have hs'2 : s' < σ := by rw [hs'def]; linarith
    have hs'A : s' ∈ A := descent_step E F hF D hD hDint P e he hgapP s s' β hsA
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have := csInf_le hbdd hs'A
    linarith
  exact exists_lt_of_csInf_lt hne (by linarith)

section Quad
variable {p : ℕ} [hpf : Fact p.Prime]

/-- four multiplicatively independent tame representatives of height `≤ H` give `(K+1)⁴`
distinct elements of `Δ` once `H^{4K} ≤ Q^{1/4}` -/
lemma quad_le (i K : ℕ) (hi : 1 ≤ i) (hQ : 4 < (p : ℝ) ^ i) (H : ℝ) (hH : 1 ≤ H)
    (hK : H ^ (4 * K) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ))
    (u : Fin 4 → ℚˣ) (hind : LinearIndependent ℤ (fun k => Additive.ofMul (u k)))
    (hgood : ∀ k, Good p (u k)) (η : Fin 4 → (ZMod (p ^ i))ˣ) (hη : ∀ k, η k ∈ Delta p i)
    (hrep : ∀ k, RankAux.Rep i (u k) (η k)) (hHt : ∀ k, ratHeight (u k) ≤ H) :
    (K + 1) ^ 4 ≤ p - 1 := by
  let P : (Fin 4 → Fin (K + 1)) → ℚ := fun e =>
    (u 0 : ℚ) ^ (e 0 : ℕ) * (u 1 : ℚ) ^ (e 1 : ℕ) * (u 2 : ℚ) ^ (e 2 : ℕ) * (u 3 : ℚ) ^ (e 3 : ℕ)
  let θ : (Fin 4 → Fin (K + 1)) → (ZMod (p ^ i))ˣ := fun e =>
    η 0 ^ (e 0 : ℕ) * η 1 ^ (e 1 : ℕ) * η 2 ^ (e 2 : ℕ) * η 3 ^ (e 3 : ℕ)
  have hθΔ : ∀ e, θ e ∈ Delta p i := fun e =>
    mul_mem (mul_mem (mul_mem (pow_mem (hη 0) _) (pow_mem (hη 1) _)) (pow_mem (hη 2) _))
      (pow_mem (hη 3) _)
  have hPrep : ∀ e, RankAux.Rep i (P e) (θ e) := by
    intro e
    have g0 := (hgood 0).pow (e 0 : ℕ)
    have g1 := (hgood 1).pow (e 1 : ℕ)
    have g2 := (hgood 2).pow (e 2 : ℕ)
    have g3 := (hgood 3).pow (e 3 : ℕ)
    exact RankAux.Rep.mul i ((g0.mul g1).mul g2) g3
      (RankAux.Rep.mul i (g0.mul g1) g2 (RankAux.Rep.mul i g0 g1 ((hrep 0).pow i _) ((hrep 1).pow i _))
        ((hrep 2).pow i _)) ((hrep 3).pow i _)
  have hPH : ∀ e, ratHeight (P e) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ) := by
    intro e
    have hk : ∀ k, ratHeight ((u k : ℚ) ^ (e k : ℕ)) ≤ H ^ K := fun k =>
      (ratHeight_pow_le _ _).trans ((pow_le_pow_left₀ (by linarith [one_le_ratHeight (u k : ℚ)])
        (hHt k) _).trans (pow_le_pow_right₀ hH (Nat.lt_succ_iff.mp (e k).2)))
    refine le_trans ?_ hK
    have n0 := one_le_ratHeight ((u 0 : ℚ) ^ (e 0 : ℕ))
    have n1 := one_le_ratHeight ((u 1 : ℚ) ^ (e 1 : ℕ))
    have n2 := one_le_ratHeight ((u 2 : ℚ) ^ (e 2 : ℕ))
    have n3 := one_le_ratHeight ((u 3 : ℚ) ^ (e 3 : ℕ))
    have hpos : (0 : ℝ) ≤ H ^ K := by positivity
    calc ratHeight (P e) ≤ ratHeight ((u 0 : ℚ) ^ (e 0 : ℕ) * (u 1 : ℚ) ^ (e 1 : ℕ) *
          (u 2 : ℚ) ^ (e 2 : ℕ)) * ratHeight ((u 3 : ℚ) ^ (e 3 : ℕ)) := ratHeight_mul_le _ _
      _ ≤ (ratHeight ((u 0 : ℚ) ^ (e 0 : ℕ) * (u 1 : ℚ) ^ (e 1 : ℕ)) *
          ratHeight ((u 2 : ℚ) ^ (e 2 : ℕ))) * ratHeight ((u 3 : ℚ) ^ (e 3 : ℕ)) :=
          mul_le_mul_of_nonneg_right (ratHeight_mul_le _ _) (by linarith)
      _ ≤ ((ratHeight ((u 0 : ℚ) ^ (e 0 : ℕ)) * ratHeight ((u 1 : ℚ) ^ (e 1 : ℕ))) *
          ratHeight ((u 2 : ℚ) ^ (e 2 : ℕ))) * ratHeight ((u 3 : ℚ) ^ (e 3 : ℕ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ratHeight_mul_le _ _)
            (by linarith)) (by linarith)
      _ ≤ ((H ^ K * H ^ K) * H ^ K) * H ^ K :=
          mul_le_mul (mul_le_mul (mul_le_mul (hk 0) (hk 1) (by linarith) hpos) (hk 2)
            (by linarith) (by positivity)) (hk 3) (by linarith) (by positivity)
      _ = H ^ (4 * K) := by ring
  have hinj : Function.Injective (fun e => (⟨θ e, hθΔ e⟩ : Delta p i)) := by
    intro e e' hee
    have hθ : θ e = θ e' := congrArg Subtype.val hee
    have hP : P e = P e' := eq_of_rep i hQ (hPrep e) (hθ ▸ hPrep e') (hPH e) (hPH e')
    have hU : (u 0 ^ (e 0 : ℕ) * u 1 ^ (e 1 : ℕ) * u 2 ^ (e 2 : ℕ) * u 3 ^ (e 3 : ℕ)) =
        u 0 ^ (e' 0 : ℕ) * u 1 ^ (e' 1 : ℕ) * u 2 ^ (e' 2 : ℕ) * u 3 ^ (e' 3 : ℕ) := by
      ext; simpa [P] using hP
    have hA := congrArg Additive.ofMul hU
    simp only [ofMul_mul, ofMul_pow] at hA
    have hz := Fintype.linearIndependent_iff.mp hind
      (fun k => ((e k : ℕ) : ℤ) - ((e' k : ℕ) : ℤ)) (by
        simp only [Fin.sum_univ_four, sub_smul, natCast_zsmul]
        rw [show (0 : Additive ℚˣ) = _ - _ from (sub_eq_zero.mpr hA).symm]
        abel)
    funext k
    have := hz k
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  have hD := card_Delta p i hi (delta_reduction_bijective p 1 i le_rfl hi)
  rw [Nat.card_eq_fintype_card] at hD
  rwa [hD] at hcard

end Quad

set_option maxHeartbeats 1000000 in
/-- **D5** (§6, end of the proof): along an unbounded set of primes with (gap), an admissible
`s < 7/18` and `β = 1/12` force rank `≤ 3`, and height packing then contradicts `R₀ ≫ p^{1/3}`. -/
lemma final_contra (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) (D : ℕ) (hD : 0 < D)
    (hDint : ∀ x : ℚ, ∃ n : ℤ, (D : ℝ) * modSym E F x = n) (P : Set ℕ) (e : ℕ) (he : e < 2)
    (hgapP : ∃ N : ℕ, ∀ p ∈ P, ∀ [Fact p.Prime], N ≤ p → ∀ j : ℕ, 2 ≤ j → j % 2 = e →
      GapProperty E F D p j) (hunb : ∀ N : ℕ, ∃ p ∈ P, p.Prime ∧ N ≤ p) : False := by
  obtain ⟨s, hsA, hs718⟩ := exists_small_admissible E F hF D hD hDint P e he hgapP (7 / 18)
    (by norm_num)
  obtain ⟨hs1, hs2, c₁, c₂, C₀, hc₁, hc₁₂, hC₀, P₀, hadm⟩ := hsA
  set β : ℝ := 1 / 12 with hβdef
  obtain ⟨c, hc, P₁, hR0⟩ := R0_lower E F hF D hD hDint s β c₁ c₂ C₀ ⟨hs1, hs2⟩
    ⟨by rw [hβdef]; norm_num, by rw [hβdef]; linarith⟩ (by rw [hβdef]; linarith) ⟨hc₁, hc₁₂⟩
  obtain ⟨Chp, hChp⟩ := height_packing 1 3
  obtain ⟨N, hN⟩ := hgapP
  set Cm := max Chp 1
  have hCm : 0 < Cm := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hev := (Filter.eventually_ge_atTop (7 : ℝ)).and <|
    (ev_rpow_ge β (1 + Real.log 6) (by norm_num)).and <|
    (ev_log_sq s (2 / c₁) (by linarith)).and <|
    (ev_rpow_ge (s - 1 / 3) (256 / c₁) (by linarith)).and <|
    (ev_rpow_ge β (125 * Cm / c + 1) (by norm_num))
  obtain ⟨P₃, h3⟩ := ev_nat hev
  obtain ⟨p, hpP, hpp, hp⟩ := hunb (max (max P₀ P₁) (max N P₃))
  haveI : Fact p.Prime := ⟨hpp⟩
  have hp0 : P₀ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hp1 : P₁ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hpN : N ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp
  have hp3 : P₃ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  obtain ⟨hx7, hB1, hB2, hB3, hB4⟩ := h3 p hp3
  set x : ℝ := (p : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  set lg := Real.log x with hlgdef
  have hlg : 0 < lg := Real.log_pos hx1
  obtain ⟨j, hj2, hje, hsc, hM⟩ := hadm p hpP hp0
  have hgap := hN p hpP hpN j hj2 hje
  have hR := hR0 p hp1 j hj2 hsc hM hgap
  set i := j / 2 with hidef
  have hi1 : 1 ≤ i := by omega
  set H := 6 * Zpar p β ^ 3 with hHdef
  have hH1 : 1 ≤ H := by
    have : 1 ≤ Zpar p β := Real.one_le_exp (by positivity)
    nlinarith [one_le_pow₀ (n := 3) this]
  have hlogH : Real.log H = Real.log 6 + 3 * x ^ β := by
    simp only [H, Zpar]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]; push_cast; ring
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlogH4 : Real.log H ≤ 4 * x ^ β := by rw [hlogH]; linarith
  have hlogH5 : 1 + Real.log H ≤ 5 * x ^ β := by rw [hlogH]; linarith
  have hlogHpos : 0 < Real.log H := by rw [hlogH]; positivity
  -- the residues and their representatives
  set Rset := Finset.univ.filter (fun η : (ZMod (p ^ i))ˣ =>
    η ∈ Delta p i ∧ HasRepOfHeight p i η H) with hRsetdef
  have hRcard : (Rset.card : ℝ) = R0 p j β := rfl
  have hrep : ∀ η ∈ Rset, ∃ r : ℚ, ratHeight r ≤ H ∧ Good p r ∧ RankAux.Rep i r η := fun η hη => by
    obtain ⟨r, h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hη).2.2
    exact ⟨r, h1, ⟨h2, h3⟩, h4⟩
  choose! r hrH hrG hrR using hrep
  set S := Rset.image r with hSdef
  have hSinj : Set.InjOn r (Rset : Set (ZMod (p ^ i))ˣ) := by
    intro η hη η' hη' h
    rw [Finset.mem_coe] at hη hη'
    exact rep_unique (hrG η hη) (hrR η hη) (h ▸ hrR η' hη')
  have hScard : S.card = Rset.card := Finset.card_image_of_injOn hSinj
  have h0S : (0 : ℚ) ∉ S := by
    intro h0
    obtain ⟨η, hη, hr0⟩ := Finset.mem_image.mp h0
    apply (hrG η hη).1
    rw [hr0]; simp
  -- `Q = p^i`, and the exponent bound `K`
  have hlogQ : Real.log ((p : ℝ) ^ i) = i * lg := by rw [Real.log_pow]
  have hQ : 4 < (p : ℝ) ^ i := by
    calc (4 : ℝ) < x ^ 1 := by rw [pow_one]; linarith
      _ ≤ (p : ℝ) ^ i := pow_le_pow_right₀ hx1.le hi1
  set z := (i * lg) / (16 * Real.log H) with hzdef
  set K := ⌊z⌋₊ with hKdef
  have hz0 : 0 ≤ z := by positivity
  have hKz : (K : ℝ) ≤ z := Nat.floor_le hz0
  have hKz' : z < K + 1 := Nat.lt_floor_add_one z
  have hK : H ^ (4 * K) ≤ ((p : ℝ) ^ i) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity), hlogQ, ← Real.exp_log (by linarith : (0:ℝ) < H),
      ← Real.exp_nat_mul, Real.exp_le_exp]
    have : (K : ℝ) * Real.log H ≤ z * Real.log H := mul_le_mul_of_nonneg_right hKz hlogHpos.le
    have e1 : z * Real.log H = i * lg / 16 := by rw [hzdef]; field_simp
    push_cast
    nlinarith
  -- rank at most three
  have hrank : mulRank (S : Set ℚ) ≤ 3 := by
    by_contra hcon
    push Not at hcon
    set T := (fun u : ℚˣ => Additive.ofMul u) '' {u : ℚˣ | (u : ℚ) ∈ (S : Set ℚ)} with hTdef
    have hTfin : T.Finite := by
      refine Set.Finite.image _ ?_
      exact (S.finite_toSet.preimage (Units.val_injective.injOn))
    obtain ⟨v, hvT, hvind⟩ := RankAux.exists_indep T hTfin 4 hcon
    have hv : ∀ k, ∃ η ∈ Rset, r η = ((Additive.toMul (v k) : ℚˣ) : ℚ) := by
      intro k
      obtain ⟨u, hu, huv⟩ := hvT k
      have hu' : (u : ℚ) ∈ S := hu
      obtain ⟨η, hη, hrη⟩ := Finset.mem_image.mp hu'
      refine ⟨η, hη, ?_⟩
      rw [hrη, ← huv]; rfl
    choose η hηR hηr using hv
    have hq := quad_le i K hi1 hQ H hH1 hK (fun k => Additive.toMul (v k)) hvind
      (fun k => (hηr k) ▸ hrG (η k) (hηR k)) η (fun k => (Finset.mem_filter.mp (hηR k)).2.1)
      (fun k => (hηr k) ▸ hrR (η k) (hηR k)) (fun k => (hηr k) ▸ hrH (η k) (hηR k))
    -- but `(K+1)^4 ≥ p`
    have h2i : (j : ℝ) ≤ 2 * i + 1 := by
      have : j ≤ 2 * i + 1 := by omega
      exact_mod_cast this
    have hjlg : c₁ * x ^ s ≤ j * lg := by rw [← Real.log_pow]; exact hsc.1
    have hlgs : lg ≤ c₁ / 2 * x ^ s := by
      have h := hB2
      rw [div_mul_eq_mul_div, div_le_iff₀ hc₁] at h
      nlinarith
    have hiQ : c₁ * x ^ s / 4 ≤ i * lg := by nlinarith
    have hxs : x ^ (s - 1 / 3) * x ^ (1 / 3 : ℝ) = x ^ s := by
      rw [← Real.rpow_add hx0]; ring_nf
    have hx13 : x ^ β * x ^ (1 / 4 : ℝ) = x ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num [hβdef]
    have hw : x ^ (1 / 4 : ℝ) ≤ (K : ℝ) + 1 := by
      refine le_trans ?_ hKz'.le
      rw [hzdef, le_div_iff₀ (by positivity)]
      have h1 : 256 / c₁ * x ^ (1 / 3 : ℝ) ≤ x ^ s := by
        rw [← hxs]; exact mul_le_mul_of_nonneg_right hB3 (by positivity)
      have h2 : 64 * x ^ (1 / 3 : ℝ) ≤ c₁ * x ^ s / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc₁] at h1
        linarith
      have h3 : x ^ (1 / 4 : ℝ) * (16 * Real.log H) ≤ 64 * x ^ (1 / 3 : ℝ) := by
        rw [← hx13]
        nlinarith [mul_le_mul_of_nonneg_left hlogH4 (show 0 ≤ 16 * x ^ (1 / 4 : ℝ) by positivity)]
      linarith
    have hx4 : x ≤ ((K : ℝ) + 1) ^ 4 := by
      calc x = (x ^ (1 / 4 : ℝ)) ^ 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
        _ ≤ ((K : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hw 4
    have hq' : (((K + 1) ^ 4 : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hq
    push_cast [Nat.cast_sub hpp.one_le] at hq'
    linarith
  -- height packing
  have hpack := hChp ℚ (by simp) S h0S hrank (Real.log H) hlogHpos.le (fun q hq => by
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hq
    rw [TailAux.absLogHeight_rat]
    exact Real.log_le_log (lt_of_lt_of_le one_pos (RankAux.one_le_ratHeight _)) (hrH η hη))
  rw [hScard, hRcard] at hpack
  have hup : (R0 p j β : ℝ) ≤ Cm * (5 * x ^ β) ^ 3 := by
    refine hpack.trans ?_
    calc Chp * (1 + Real.log H) ^ 3 ≤ Cm * (1 + Real.log H) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ Cm * (5 * x ^ β) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogH5 3) hCm.le
  have hx14 : (x ^ β) ^ 3 = x ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num [hβdef]
  have hx13 : x ^ β * x ^ (1 / 4 : ℝ) = x ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num [hβdef]
  have hB4' : 125 * Cm < c * x ^ β := by
    have h := hB4
    rw [div_add_one hc.ne', div_le_iff₀ hc] at h
    linarith
  have : c * x ^ (1 / 3 : ℝ) ≤ Cm * 125 * x ^ (1 / 4 : ℝ) := by
    have := hR.trans hup
    rw [mul_pow, hx14] at this
    linarith
  rw [← hx13] at this
  have h14 : 0 < x ^ (1 / 4 : ℝ) := by positivity
  nlinarith

lemma unbounded_of_union {A B C : Set ℕ} (h : ∀ N : ℕ, ∃ p ∈ A ∪ B ∪ C, N ≤ p) :
    (∀ N : ℕ, ∃ p ∈ A, N ≤ p) ∨ (∀ N : ℕ, ∃ p ∈ B, N ≤ p) ∨ (∀ N : ℕ, ∃ p ∈ C, N ≤ p) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨Na, ha⟩, ⟨Nb, hb⟩, ⟨Nc, hc⟩⟩ := hcon
  obtain ⟨p, hp, hNp⟩ := h (max (max Na Nb) Nc)
  rcases hp with (hp | hp) | hp
  · exact absurd (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNp) (not_le.mpr (ha p hp))
  · exact absurd (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNp) (not_le.mpr (hb p hp))
  · exact absurd (le_trans (le_max_right _ _) hNp) (not_le.mpr (hc p hp))

end DescentAux

open DescentAux in
/-- **Theorem** (§1). For a fixed elliptic curve `E/ℚ` with attached newform `f`, for all
sufficiently large good primes `p` and every topological generator `γ` of `1 + pℤ_p`:
`μ(L_p(E)) = 0` if `p ∤ a_p`, and `μ(L_p^+(E)) = μ(L_p^-(E)) = 0` if `a_p = 0`. -/
theorem main_theorem (E : WeierstrassCurve ℚ) [E.IsElliptic] {M : ℕ} [NeZero M]
    (F : Newform M 2) (hF : E.IsNewformOf F) :
    ∃ P₀ : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P₀ ≤ p → IsGoodPrime E p →
      ∀ γ : ℤ_[p]ˣ, IsTopGenerator p γ →
        (¬ (p : ℤ) ∣ ap E p → MuVanishes p (ordinaryPAdicL E F p γ)) ∧
        (ap E p = 0 →
          MuVanishes p (signedPAdicL E F p 0 γ) ∧ MuVanishes p (signedPAdicL E F p 1 γ)) := by
  obtain ⟨D, hD, hDint⟩ := exists_denominator E F hF
  obtain ⟨Po, hPo⟩ := exists_ordinaryInterpolant E F hF D hD hDint
  obtain ⟨Ps, hPs⟩ := exists_signedInterpolant E F hF D hD hDint
  set B := max (max Po Ps) (D + 5)
  -- the three sets of exceptional primes
  set Xo : Set ℕ := {p | ∃ _ : Fact p.Prime, B ≤ p ∧ IsGoodPrime E p ∧ ¬ (p : ℤ) ∣ ap E p ∧
      ∃ γ : ℤ_[p]ˣ, IsTopGenerator p γ ∧ ¬ MuVanishes p (ordinaryPAdicL E F p γ)}
  set Xs : ℕ → Set ℕ := fun e => {p | ∃ _ : Fact p.Prime, B ≤ p ∧ IsGoodPrime E p ∧ ap E p = 0 ∧
      ∃ γ : ℤ_[p]ˣ, IsTopGenerator p γ ∧ ¬ MuVanishes p (signedPAdicL E F p e γ)}
  have hB : ∀ p, B ≤ p → Po ≤ p ∧ Ps ≤ p ∧ 5 ≤ p ∧ ¬ p ∣ D := by
    intro p hp
    refine ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp,
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp,
      by have := le_trans (le_max_right _ _) hp; omega, fun hdvd => ?_⟩
    have := Nat.le_of_dvd hD hdvd
    have := le_trans (le_max_right _ _) hp
    omega
  have hgapo : ∃ N : ℕ, ∀ p ∈ Xo, ∀ [Fact p.Prime], N ≤ p → ∀ j : ℕ, 2 ≤ j → j % 2 = 0 →
      GapProperty E F D p j := by
    refine ⟨0, fun p hp _ _ j hj _ => ?_⟩
    obtain ⟨_, hBp, hgood, hord, γ, hγ, hmu⟩ := hp
    obtain ⟨h1, -, h5, hnD⟩ := hB p hBp
    exact gap_of_ordinary E F hF D hD hDint p h5 hgood hord γ hγ
      (hPo p h1 hgood hnD hord γ hγ) hmu j hj
  have hgaps : ∀ e < 2, ∃ N : ℕ, ∀ p ∈ Xs e, ∀ [Fact p.Prime], N ≤ p → ∀ j : ℕ, 2 ≤ j →
      j % 2 = e → GapProperty E F D p j := by
    refine fun e he => ⟨0, fun p hp _ _ j hj hje => ?_⟩
    obtain ⟨_, hBp, hgood, hss, γ, hγ, hmu⟩ := hp
    obtain ⟨-, h1, h5, hnD⟩ := hB p hBp
    exact gap_of_signed E F hF D hD hDint p h5 hgood hss e he γ hγ
      (hPs p h1 hgood hnD hss e he γ hγ) hmu j hj hje
  by_contra hcon
  have hunb : ∀ N : ℕ, ∃ p ∈ Xo ∪ Xs 0 ∪ Xs 1, N ≤ p := by
    intro N
    by_contra hN
    push Not at hN
    apply hcon
    refine ⟨max N B, fun p hp hle hgood γ hγ => ?_⟩
    have hBp : B ≤ p := le_trans (le_max_right _ _) hle
    have hNp : N ≤ p := le_trans (le_max_left _ _) hle
    refine ⟨fun hord => ?_, fun hss => ⟨?_, ?_⟩⟩
    · by_contra hmu
      exact absurd hNp (not_le.mpr (hN p (Or.inl (Or.inl ⟨hp, hBp, hgood, hord, γ, hγ, hmu⟩))))
    · by_contra hmu
      exact absurd hNp (not_le.mpr (hN p (Or.inl (Or.inr ⟨hp, hBp, hgood, hss, γ, hγ, hmu⟩))))
    · by_contra hmu
      exact absurd hNp (not_le.mpr (hN p (Or.inr ⟨hp, hBp, hgood, hss, γ, hγ, hmu⟩)))
  rcases unbounded_of_union hunb with h | h | h
  · exact final_contra E F hF D hD hDint Xo 0 (by norm_num) hgapo
      (fun N => let ⟨p, hp, hNp⟩ := h N; ⟨p, hp, hp.1.out, hNp⟩)
  · exact final_contra E F hF D hD hDint (Xs 0) 0 (by norm_num) (hgaps 0 (by norm_num))
      (fun N => let ⟨p, hp, hNp⟩ := h N; ⟨p, hp, hp.1.out, hNp⟩)
  · exact final_contra E F hF D hD hDint (Xs 1) 1 (by norm_num) (hgaps 1 (by norm_num))
      (fun N => let ⟨p, hp, hNp⟩ := h N; ⟨p, hp, hp.1.out, hNp⟩)

end MuZero
