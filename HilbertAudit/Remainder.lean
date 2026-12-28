import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The final radial integration for two planar blocks. The assumptions on the
simplex integral I are stated explicitly in `volume_three_terms`. This file
does not assert that the simplex estimate itself has been formalized.
-/

noncomputable section
open MeasureTheory Set Real
namespace HilbertAudit.Remainder

variable {a b M : ℝ} {f : ℝ → ℝ}

private theorem majorant_integrable (M : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ => M / y^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  refine continuousOn_const.div (continuousOn_id.pow 2) ?_
  intro y hy
  have : 0 < y := lt_of_lt_of_le zero_lt_one (ha.trans hy.1)
  exact pow_ne_zero _ this.ne'

private theorem error_integrable (hf : Measurable f)
    (h : ∀ y : ℝ, 1 ≤ y → |f y| ≤ M / y^2) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b := by
  apply (majorant_integrable M ha hab).mono_fun' hf.aestronglyMeasurable
  rw [uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs]
  exact h y (ha.trans hy.1.le)

private theorem interval_bound (h : ∀ y : ℝ, 1 ≤ y → |f y| ≤ M / y^2)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    |∫ y in a..b, f y| ≤ M / a - M / b := by
  have hzero : (0:ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    intro hz
    linarith [hz.1]
  calc
    _ ≤ ∫ y in a..b, M / y^2 := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le hab _ (majorant_integrable M ha hab)
      exact Filter.Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs]
        exact h y (ha.trans hy.1.le)
    _ = ∫ y in a..b, M * y^(-2:ℤ) := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp
      rw [div_eq_mul_inv, zpow_neg, ← zpow_natCast]
      norm_num
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hzero⟩)]
      norm_num
      ring

/-- Absolute tail bound, obtained by intersecting the intervals of possible
limits. The constant is independent of the endpoint Y. -/
theorem integral_constant (hf : Measurable f) (hM : 0 ≤ M)
    (h : ∀ y : ℝ, 1 ≤ y → |f y| ≤ M / y^2) :
    ∃ c : ℝ, ∀ Y : ℝ, 1 ≤ Y → |(∫ y in 1..Y, f y) - c| ≤ M / Y := by
  let F := fun x : ℝ => ∫ y in 1..x, f y
  have close : ∀ x z : ℝ, 1 ≤ x → x ≤ z → |F z - F x| ≤ M / x - M / z := by
    intro x z hx hxz
    have eq : F x + (∫ y in x..z, f y) = F z :=
      intervalIntegral.integral_add_adjacent_intervals
        (error_integrable hf h le_rfl hx) (error_integrable hf h hx hxz)
    rw [← eq, add_sub_cancel_left]
    exact interval_bound h hx hxz
  have pairwise : ∀ x z : ℝ, 1 ≤ x → 1 ≤ z → F x - M / x ≤ F z + M / z := by
    intro x z hx hz
    rcases le_total x z with hxz | hzx
    · linarith [(abs_le.mp (close x z hx hxz)).1,
        div_nonneg hM (zero_le_one.trans hz)]
    · linarith [(abs_le.mp (close z x hz hzx)).2,
        div_nonneg hM (zero_le_one.trans hx)]
  let S := (fun x => F x - M / x) '' Ici 1
  have nne : S.Nonempty := ⟨_, 1, mem_Ici.mpr le_rfl, rfl⟩
  have hb : BddAbove S := by
    refine ⟨F 1 + M / 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact pairwise x 1 hx le_rfl
  refine ⟨sSup S, fun Y hY => abs_le.mpr ?_⟩
  have lo : F Y - M / Y ≤ sSup S := le_csSup hb ⟨Y, hY, rfl⟩
  have hi : sSup S ≤ F Y + M / Y := by
    apply csSup_le nne
    rintro _ ⟨x, hx, rfl⟩
    exact pairwise x Y hx hY
  change -(M / Y) ≤ F Y - sSup S ∧ F Y - sSup S ≤ M / Y
  constructor <;> linarith

/-- Y is H^(-1/2), with H the radial boundary deficit. -/
def endpoint (R : ℝ) := √((exp (2*R) + 1) / 2)

/-- The radial integral after the substitution y = 1/√h, with ω₄ = π²/2. -/
def radialVolume (I : ℝ → ℝ) (R : ℝ) :=
  8 * π^2 * ∫ y in 1..endpoint R, y * I (1/y^2)

private theorem endpoint_bounds {R : ℝ} (hR : 0 ≤ R) :
    1 ≤ endpoint R ∧ (endpoint R)^2 = (exp (2*R) + 1) / 2 ∧
    exp R / 2 ≤ endpoint R ∧
    |endpoint R - √2 * exp R / 2| ≤ exp (-R) := by
  have ht := exp_pos R
  have hY : 1 ≤ endpoint R := Real.one_le_sqrt.mpr (by
    linarith [Real.one_le_exp (show 0 ≤ 2*R by positivity)])
  have hsq : (endpoint R)^2 = (exp (2*R) + 1) / 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨hY, hsq, ?_⟩
  rw [two_mul R, exp_add] at hsq
  let z := √2 * exp R / 2
  have hz : 0 ≤ z := by unfold z; positivity
  have hz2 : z^2 = exp R * exp R / 2 := by
    unfold z
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hlow : exp R / 2 ≤ endpoint R := by
    nlinarith [sq_nonneg (exp R)]
  have hdiff : 0 ≤ endpoint R - z := by nlinarith
  refine ⟨hlow, ?_⟩
  change |endpoint R - z| ≤ exp (-R)
  rw [abs_of_nonneg hdiff, Real.exp_neg, ← one_div, le_div_iff₀ ht]
  nlinarith [mul_le_mul_of_nonneg_left (show exp R ≤ 2*(endpoint R + z) by linarith) hdiff]

variable {I : ℝ → ℝ} {κ : ℝ}

private theorem radial_constant (hI : Measurable I) (hM : 0 ≤ M)
    (h : ∀ y : ℝ, 1 ≤ y → |I (1/y^2) - (2/5 - 2*κ/y)| ≤ M / y^3) :
    ∃ c : ℝ, ∀ Y : ℝ, 1 ≤ Y →
      |(∫ y in 1..Y, y * I (1/y^2)) - (Y^2/5 - 2*κ*Y + c)| ≤ M / Y := by
  let g := fun y : ℝ => (2/5)*y - 2*κ
  let f := fun y : ℝ => y * I (1/y^2) - g y
  have hf : Measurable f := by
    unfold f g
    exact (measurable_id.mul (hI.comp (measurable_const.div (measurable_id.pow_const 2)))).sub
      ((measurable_const.mul measurable_id).sub measurable_const)
  have ferr : ∀ y : ℝ, 1 ≤ y → |f y| ≤ M / y^2 := by
    intro y hy
    have hpos : 0 < y := zero_lt_one.trans_le hy
    have heq : f y = y * (I (1/y^2) - (2/5 - 2*κ/y)) := by
      unfold f g
      field_simp
    rw [heq, abs_mul, abs_of_pos hpos]
    refine (mul_le_mul_of_nonneg_left (h y hy) hpos.le).trans_eq ?_
    field_simp
  obtain ⟨c, hc⟩ := integral_constant hf hM ferr
  refine ⟨c - 1/5 + 2*κ, fun Y hY => ?_⟩
  have hl : IntervalIntegrable (fun y : ℝ => (2/5)*y) volume 1 Y :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hr : IntervalIntegrable (fun _ : ℝ => 2*κ) volume 1 Y :=
    continuous_const.intervalIntegrable _ _
  have hg : IntervalIntegrable g volume 1 Y := hl.sub hr
  have hid : (fun y : ℝ => y * I (1/y^2)) = fun y => f y + g y := by
    ext y
    exact (sub_add_cancel _ _).symm
  rw [hid, intervalIntegral.integral_add (error_integrable hf ferr le_rfl hY) hg]
  unfold g
  rw [intervalIntegral.integral_sub hl hr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  convert hc Y hY using 2
  ring

/-- A cubic error in the simplex integral gives an exponentially decaying
absolute error in the volume, after subtracting two growing terms and a
constant. The bound holds for every nonnegative radius. -/
theorem volume_three_terms (hI : Measurable I) (hM : 0 ≤ M) (hk : 0 ≤ κ)
    (h : ∀ y : ℝ, 1 ≤ y → |I (1/y^2) - (2/5 - 2*κ/y)| ≤ M / y^3) :
    ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
      |radialVolume I R - (4*π^2/5 * exp (2*R) - 8*√2*π^2*κ * exp R + C)|
        ≤ 16*π^2*(M+κ) * exp (-R) := by
  obtain ⟨c, hc⟩ := radial_constant hI hM h
  refine ⟨8*π^2*(c + 1/10), fun R hR => ?_⟩
  obtain ⟨hY, hsq, hlow, hdiff⟩ := endpoint_bounds hR
  have htail := (hc (endpoint R) hY).trans
    (div_le_div_of_nonneg_left hM (by positivity) hlow)
  have htail' : M / (exp R / 2) = 2*M*exp (-R) := by
    rw [exp_neg]
    field_simp
  rw [htail'] at htail
  let x := ∫ y in 1..endpoint R, y * I (1/y^2)
  let u := x - ((endpoint R)^2/5 - 2*κ*endpoint R + c)
  let v := endpoint R - √2*exp R/2
  have h1 : |u| ≤ 2*M*exp (-R) := htail
  have h2 : |v| ≤ exp (-R) := hdiff
  have h3 : |u + (-2*κ)*v| ≤ 2*M*exp (-R) + 2*κ*exp (-R) := by
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, abs_of_nonpos (show -2*κ ≤ 0 by linarith), neg_mul (2:ℝ) κ, neg_neg]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have eq : radialVolume I R -
      (4*π^2/5 * exp (2*R) - 8*√2*π^2*κ * exp R + 8*π^2*(c + 1/10)) =
      8*π^2*(u + (-2*κ)*v) := by
    unfold radialVolume u v x
    rw [hsq]
    ring
  rw [eq, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 8*π^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 8*π^2)).trans_eq ?_
  ring

/-- Connect the radial integral to the h-variable integral of the manuscript. -/
theorem radial_substitution (hI : ContinuousOn I (Ioc 0 1)) {R : ℝ} (hR : 0 ≤ R) :
    4*π^2 * (∫ h in (2/(exp (2*R)+1))..1, I h / h^2) = radialVolume I R := by
  obtain ⟨hY, hsq, -⟩ := endpoint_bounds hR
  let Y := endpoint R
  let F := fun y : ℝ => 1 / y^2
  let F' := fun y : ℝ => -2 / y^3
  let G := fun h : ℝ => I h / h^2
  have hy : ∀ x ∈ uIcc 1 Y, 1 ≤ x := by
    rw [uIcc_of_le hY]
    exact fun _ hx => hx.1
  have hF : ∀ x ∈ uIcc 1 Y, HasDerivAt F (F' x) x := by
    intro x hx
    have hpos : 0 < x := zero_lt_one.trans_le (hy x hx)
    have hd := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id x).pow 2)
      (show (id ^ 2 : ℝ → ℝ) x ≠ 0 from pow_ne_zero _ hpos.ne')
    convert hd using 1
    simp [F']
    field_simp
  have hF' : ContinuousOn F' (uIcc 1 Y) := by
    refine continuousOn_const.div (continuousOn_id.pow 3) ?_
    intro x hx
    exact pow_ne_zero _ (zero_lt_one.trans_le (hy x hx)).ne'
  have hG : ContinuousOn G (F '' uIcc 1 Y) := by
    have hs : F '' uIcc 1 Y ⊆ Ioc 0 1 := by
      rintro _ ⟨x,hx,rfl⟩
      have hpos : 0 < x := zero_lt_one.trans_le (hy x hx)
      unfold F
      exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < x^2)).mpr (by nlinarith [hy x hx])⟩
    exact (hI.mono hs).div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (hs hx).1.ne')
  have sub := intervalIntegral.integral_comp_mul_deriv' hF hF' hG
  have simpInt : (∫ y in 1..Y, (G ∘ F) y * F' y) =
      (-2) * (∫ y in 1..Y, y * I (1/y^2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hpos : 0 < x := zero_lt_one.trans_le (hy x hx)
    simp only [Function.comp_apply, F, F', G]
    field_simp
  have hFY : F Y = 2/(exp (2*R)+1) := by
    unfold F Y
    rw [hsq]
    field_simp
  rw [simpInt, hFY, show F 1 = 1 by norm_num [F]] at sub
  rw [intervalIntegral.integral_symm]
  unfold G Y at sub
  unfold radialVolume
  linarith only [congrArg (fun z : ℝ => 4*π^2*z) sub]

/-- The estimate in the original h-variable. One can enlarge M to cover
any fixed compact subinterval away from zero by continuity of I. -/
theorem volume_three_terms_h (hm : Measurable I) (hc : ContinuousOn I (Ioc 0 1))
    (hM : 0 ≤ M) (hk : 0 ≤ κ)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, |I t - (2/5 - 2*κ*√t)| ≤ M * (√t)^3) :
    ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R →
      |4*π^2 * (∫ t in (2/(exp (2*R)+1))..1, I t / t^2) -
        (4*π^2/5 * exp (2*R) - 8*√2*π^2*κ * exp R + C)|
        ≤ 16*π^2*(M+κ) * exp (-R) := by
  have h' : ∀ y : ℝ, 1 ≤ y → |I (1/y^2) - (2/5 - 2*κ/y)| ≤ M / y^3 := by
    intro y hy
    have hp : 0 < y := zero_lt_one.trans_le hy
    have h0 := h (1/y^2) ⟨by positivity,
      (div_le_iff₀ (by positivity : 0 < y^2)).mpr (by nlinarith)⟩
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hp.le,
      div_pow, one_pow, ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one] at h0
    exact h0
  obtain ⟨C, hC⟩ := volume_three_terms hm hM hk h'
  exact ⟨C, fun R hR => by rw [radial_substitution hc hR]; exact hC R hR⟩

#print axioms majorant_integrable
#print axioms error_integrable
#print axioms interval_bound
#print axioms endpoint_bounds
#print axioms radial_constant
end HilbertAudit.Remainder
end
