import Solution
open MuZero
open UpperHalfPlane HeckeRing.GL2 Complex Polynomial
open scoped Classical ComplexConjugate

namespace MuZero.Up4A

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
  exact DescentAux.neg_mem_Delta' hp2 h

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

end MuZero.Up4A

namespace MuZero.Up4B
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
  DescentAux.Delta_reduce (Nat.div_le_self j 2) h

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
    exact DescentAux.rep_unique (hrG a ha) (hrR a ha) (hab ▸ hrR b hb)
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

end MuZero.Up4B

namespace MuZero.Up4C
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

end MuZero.Up4C
