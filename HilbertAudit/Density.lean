import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebra and geometry in the Hilbert ball density calculation

The travel-time argument uses the unit ball of an arbitrary real normed space.
In particular the result is applicable to the sum of Euclidean block norms.
The slice identities are pointwise. The angular integrals and a relative
error bound for the integrated bracket are verified below. This file does
not identify a particular integral with a geometric volume or prove the
final asymptotic formula.
-/

noncomputable section

namespace HilbertAudit.Density

section Exit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p v w : E} {a b s : ℝ}

/-- The radial equation has a strictly decreasing residual, even across zero. -/
theorem exit_strict (hp : ‖p‖ < 1) (v : E) :
    StrictAnti (fun r : ℝ => ‖r • p + v‖ - r) := by
  intro x y hxy
  dsimp
  have h := norm_sub_norm_le (y • p + v) (x • p + v)
  rw [add_sub_add_right_eq_sub, ← sub_smul, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr hxy.le)] at h
  linarith [mul_lt_mul_of_pos_left hp (sub_pos.mpr hxy)]

/-- Existence and uniqueness of the positive-direction exit coefficient.
The equation forces the solution to be nonnegative, including v = 0. -/
theorem exit_unique (hp : ‖p‖ < 1) (v : E) :
    ∃! r : ℝ, ‖r • p + v‖ = r := by
  let f : ℝ → ℝ := fun r => ‖r • p + v‖ - r
  let R : ℝ := ‖v‖ / (1 - ‖p‖)
  have hd := sub_pos.mpr hp
  have hR : 0 ≤ R := div_nonneg (norm_nonneg v) hd.le
  have hR' : R * (1 - ‖p‖) = ‖v‖ := div_mul_cancel₀ _ hd.ne'
  have h0 : 0 ≤ f 0 := by simp [f]
  have h1 : f R ≤ 0 := by
    have h := norm_add_le (R • p) v
    rw [norm_smul, Real.norm_of_nonneg hR] at h
    dsimp only [f]
    linarith
  have hc : Continuous f :=
    (((continuous_id.smul continuous_const).add continuous_const).norm.sub continuous_id)
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc' hR hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f R) (f 0) from ⟨h1, h0⟩)
  refine ⟨r, sub_eq_zero.mp hr, ?_⟩
  intro y hy
  exact (exit_strict hp v).injective ((sub_eq_zero.mpr hy).trans hr.symm)

/-- A strict comparison at s is equivalent to being past the unique root. -/
theorem exit_iff (hp : ‖p‖ < 1) (ha : ‖a • p + v‖ = a) (s : ℝ) :
    ‖s • p + v‖ < s ↔ a < s := by
  constructor
  · intro hs
    by_contra h
    have h' := (exit_strict hp v).antitone (le_of_not_gt h)
    linarith
  · intro hs
    have h' := exit_strict hp v hs
    dsimp at h'
    linarith

/-- A shear of the double-cone slice turns the two defining inequalities
into an interval. It applies also to times outside [-1,1]. -/
theorem shear_iff (hp : ‖p‖ < 1) (ha : ‖a • p + v‖ = a)
    (hb : ‖b • p + -v‖ = b) (s : ℝ) :
    (‖p + (v + s • p)‖ < 1 + s ∧ ‖p - (v + s • p)‖ < 1 - s) ↔
    (a - 1 < s ∧ s < 1 - b) := by
  have h1 : p + (v + s • p) = (1 + s) • p + v := by
    rw [add_smul, one_smul, add_assoc, add_comm v]
  have h2 : p - (v + s • p) = (1 - s) • p + -v := by
    rw [sub_smul, one_smul, sub_eq_add_neg, neg_add_rev, ← add_assoc, sub_eq_add_neg]
  rw [h1, h2, exit_iff hp ha, exit_iff hp hb]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The two fibers have the advertised lengths before taking their positive parts. -/
theorem fiber_widths (a b : ℝ) :
    (1 - b) - (a - 1) = 2 * (1 - (a + b) / 2) := by ring

/-- The inverse map on the full vector space, evaluated at a root. -/
theorem inverse_at_root (ha : ‖a • p + v‖ = a) :
    let w := v + (a - 1) • p
    ‖p + w‖ = a ∧ w + (1 - ‖p + w‖) • p = v := by
  have h : p + (v + (a - 1) • p) = a • p + v := by
    rw [add_comm v, ← add_assoc, sub_smul, one_smul, add_sub_cancel]
  dsimp only
  rw [h, ha, add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]
  exact ⟨rfl, rfl⟩

/-- The original coordinate change, from the two-focus body to the
Hilbert tangent ball, with no differentiation of the norm. -/
theorem ellipse_iff_tangent (hp : ‖p‖ < 1)
    (hv : v = w + (1 - ‖p + w‖) • p)
    (ha : ‖a • p + v‖ = a) (hb : ‖b • p + -v‖ = b) :
    ‖p + w‖ + ‖p - w‖ < 2 ↔ a + b < 2 := by
  have hw : ‖p + w‖ • p + v = p + w := by
    rw [hv, add_comm w, ← add_assoc, ← add_smul, add_sub_cancel, one_smul]
  have hid : ‖p + w‖ = a :=
    (exit_unique hp v).unique (by rw [hw]) ha
  have he : (2 - a) • p + -v = p - w := by
    rw [hv, hid, neg_add_rev, ← add_assoc, ← neg_smul, ← add_smul,
      show 2 - a + -(1 - a) = (1 : ℝ) by ring, one_smul, sub_eq_add_neg]
  rw [hid, add_comm a, ← lt_sub_iff_add_lt, ← he, exit_iff hp hb]
  constructor <;> intro h <;> linarith

end Exit

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : E}

/-- Reciprocal travel time in a norm ball. -/
def exitCoeff (hp : ‖p‖ < 1) (v : E) : ℝ := Classical.choose (exit_unique hp v).exists

theorem exit_spec (hp : ‖p‖ < 1) (v : E) :
    ‖exitCoeff hp v • p + v‖ = exitCoeff hp v :=
  Classical.choose_spec (exit_unique hp v).exists

theorem exit_homogeneous (hp : ‖p‖ < 1) (v : E) {r : ℝ} (hr : 0 ≤ r) :
    exitCoeff hp (r • v) = r * exitCoeff hp v := by
  refine (exit_unique hp _).unique (exit_spec hp _) ?_
  rw [mul_smul, ← smul_add, norm_smul, Real.norm_of_nonneg hr, exit_spec]

def tangentNorm (hp : ‖p‖ < 1) (v : E) : ℝ :=
  (exitCoeff hp v + exitCoeff hp (-v)) / 2

theorem tangent_homogeneous (hp : ‖p‖ < 1) (v : E) {r : ℝ} (hr : 0 ≤ r) :
    tangentNorm hp (r • v) = r * tangentNorm hp v := by
  unfold tangentNorm
  rw [← smul_neg, exit_homogeneous hp v hr, exit_homogeneous hp (-v) hr]
  ring

def toTangent (p w : E) : E := w + (1 - ‖p + w‖) • p

theorem toTangent_bounds (p w z : E) :
    (1 - ‖p‖) * ‖w - z‖ ≤ ‖toTangent p w - toTangent p z‖ ∧
    ‖toTangent p w - toTangent p z‖ ≤ (1 + ‖p‖) * ‖w - z‖ := by
  let d := (‖p + z‖ - ‖p + w‖) • p
  have e : toTangent p w - toTangent p z = (w - z) + d := by
    unfold toTangent
    rw [add_sub_add_comm, ← sub_smul, show 1 - ‖p + w‖ - (1 - ‖p + z‖) =
      ‖p + z‖ - ‖p + w‖ by ring]
  have hb : ‖d‖ ≤ ‖w-z‖ * ‖p‖ := by
    dsimp only [d]
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg p)
    have h := abs_norm_sub_norm_le (p + z) (p + w)
    rwa [add_sub_add_left_eq_sub, norm_sub_rev z w] at h
  have hlo := norm_sub_norm_le (w - z) (-d)
  rw [sub_neg_eq_add, norm_neg] at hlo
  rw [e]
  constructor <;> linarith [norm_add_le (w - z) d]

/-- The entire geometric bijection underlying the original change of variables. -/
theorem ellipse_bijOn (hp : ‖p‖ < 1) :
    Set.BijOn (toTangent p) {w : E | ‖p + w‖ + ‖p - w‖ < 2}
      {v : E | tangentNorm hp v < 1} := by
  have hiff (w : E) : ‖p + w‖ + ‖p - w‖ < 2 ↔ tangentNorm hp (toTangent p w) < 1 := by
    rw [ellipse_iff_tangent hp (show toTangent p w = w + (1 - ‖p + w‖) • p from rfl)
      (exit_spec hp _) (exit_spec hp _)]
    unfold tangentNorm
    simp only [div_lt_iff₀ (show (0:ℝ)<2 by norm_num), one_mul]
  refine ⟨fun w hw => (hiff w).mp hw, ?_, ?_⟩
  · intro w _ z _ h
    by_contra hn
    have hl := (toTangent_bounds p w z).1
    rw [h, sub_self, norm_zero] at hl
    exact (not_lt_of_ge hl) (mul_pos (sub_pos.mpr hp) (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  · intro v hv
    let w := v + (exitCoeff hp v - 1) • p
    have h : toTangent p w = v := (inverse_at_root (exit_spec hp v)).2
    exact ⟨w, (hiff w).mpr (h.symm ▸ (show tangentNorm hp v < 1 from hv)), h⟩

end Map

section Ellipses

/-- One block. Replace the angle theta by pi - theta for the other focus. -/
theorem focal_distance {ρ t b : ℝ} (hρ : t < ρ) (ht : 0 ≤ t)
    (hb : b^2 = ρ^2 - t^2) (θ : ℝ) :
    Real.sqrt ((t + ρ * Real.cos θ)^2 + (b * Real.sin θ)^2) =
      ρ + t * Real.cos θ := by
  have h : 0 ≤ ρ + t * Real.cos θ := by
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) ht]
  have he : (t + ρ * Real.cos θ)^2 + (b * Real.sin θ)^2 = (ρ + t * Real.cos θ)^2 := by
    rw [mul_pow b, hb]
    linear_combination (ρ^2 - t^2) * Real.sin_sq_add_cos_sq θ
  rw [he, Real.sqrt_sq h]

/-- The two-focus sublevel set becomes the simplex after summing blocks. -/
theorem focus_sum_iff {ι : Type*} (S : Finset ι) (t x z : ι → ℝ) {h : ℝ}
    (hh : 0 < h) (hs : h = 1 - ∑ i ∈ S, t i) :
    ((∑ i ∈ S, (t i + h * x i + z i)) + (∑ i ∈ S, (t i + h * x i - z i)) < 2)
      ↔ (∑ i ∈ S, x i) < 1 := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ hh]
  constructor <;> intro H <;> linarith

/-- Determinant of the displayed matrix of partial derivatives for a single block. -/
theorem ellipse_det {ρ t b h : ℝ} (hb : 0 < b) (he : b^2 = ρ^2 - t^2)
    (θ : ℝ) :
    (h * Real.cos θ) * (b * Real.cos θ) -
    (-ρ * Real.sin θ) * (h * ρ / b * Real.sin θ) =
    h * (ρ^2 - t^2 * Real.cos θ ^ 2) / b := by
  field_simp
  linear_combination h * Real.cos θ ^ 2 * he + h * ρ^2 * Real.sin_sq_add_cos_sq θ

theorem det_correction {ρ t h x c : ℝ} (hr : ρ = t + h*x) (hd : 0 < ρ + t*c) :
    t - t*(t+ρ*c)/(ρ+t*c) = h*t*x*(1-c)/(ρ+t*c) := by
  apply (eq_div_iff hd.ne').mpr
  rw [sub_mul, div_mul_cancel₀ _ hd.ne']
  rw [hr]
  ring

theorem angle_cancellation {ρ t c : ℝ} (hd : 0 < ρ + t*c) :
    (ρ^2 - t^2*c^2) * ((1-c)/(ρ+t*c)) = (1-c)*(ρ-t*c) := by
  field_simp
  ring

/-- Algebra of the cosine moments after eliminating the linear term and
replacing cos² by its mean. This statement does not perform integration. -/
theorem angle_expansion (ρ t c : ℝ) :
    (ρ^2 - t^2*c^2 = (2*ρ^2 - t^2)/2 - t^2*(c^2-1/2)) ∧
    ((1-c)*(ρ-t*c) = (2*ρ+t)/2 - (ρ+t)*c + t*(c^2-1/2)) := by
  constructor <;> ring

end Ellipses

/-- Factoring the one-block angular integral. -/
def A (u : ℝ) := Real.sqrt 2 * (1 + 4*u + 2*u^2) / Real.sqrt (2+u)
def B (u : ℝ) := Real.sqrt 2 * (3 + 2*u) / Real.sqrt (2+u)

theorem A_at_zero : A 0 = 1 := by
  simp [A, div_self, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

theorem B_at_zero : B 0 = 3 := by
  have h : 0 < Real.sqrt 2 := by positivity
  simp only [B, mul_zero, add_zero]
  field_simp

/-- The lower bound on the density denominator is uniform, even if
one of the Euclidean blocks approaches zero. -/
theorem A_lower {u : ℝ} (hu : 0 ≤ u) : 1 ≤ A u := by
  have h : 0 < Real.sqrt (2+u) := by positivity
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [A, le_div_iff₀ h, one_mul]
  have hl : Real.sqrt (2+u) ≤ Real.sqrt 2 * (1+u) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by linarith : 0 ≤ 2+u), mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [sq_nonneg u]
  exact hl.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) h2.le)

theorem B_lower {u : ℝ} (hu : 0 ≤ u) : 3 ≤ B u := by
  have h : 0 < Real.sqrt (2+u) := by positivity
  rw [B, le_div_iff₀ h]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2+u), mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [sq_nonneg u]

theorem A_upper {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : A u ≤ 1 + 6*u := by
  have h : 0 < Real.sqrt (2+u) := by positivity
  have hs := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2+u by linarith)
  rw [A, div_le_iff₀ h, mul_comm (1 + 6*u)]
  exact mul_le_mul hs (by nlinarith [mul_le_mul_of_nonneg_left hu' hu])
    (by positivity) h.le

theorem B_upper {u : ℝ} (hu : 0 ≤ u) : B u ≤ 3 + 2*u := by
  have h : 0 < Real.sqrt (2+u) := by positivity
  rw [B, div_le_iff₀ h, mul_comm (3 + 2*u)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity)

/-- Upper bound near u = 0, formulated for any finite family of blocks.
This applies to the product in the sheared two-focus formula. -/
theorem A_product_bounds {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    (h : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1) :
    1 ≤ ∏ i ∈ S, A (u i) ∧
    (∏ i ∈ S, A (u i)) - 1 ≤ 7^S.card * ∑ i ∈ S, u i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨hl, hr⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨h0, h1⟩ := h a (Finset.mem_insert_self _ _)
    have hA := A_lower h0
    have hA' := A_upper h0 h1
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    constructor
    · exact one_le_mul_of_one_le_of_one_le hA hl
    · have h7 : (1 : ℝ) ≤ 7^S.card := one_le_pow₀ (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right (show A (u a) ≤ 7 by linarith)
        (sub_nonneg.mpr hl)
      nlinarith only [hA', h2, hr, mul_le_mul_of_nonneg_right h7 h0, h0]

section Angular

open Real intervalIntegral
open MeasureTheory (volume)

/-- Both moments are definite Lebesgue integrals over a full revolution. -/
theorem angular_integrals (ρ t : ℝ) :
    (∫ θ : ℝ in 0..2*π, (ρ^2 - t^2*(cos θ)^2)) = π*(2*ρ^2-t^2) ∧
    (∫ θ : ℝ in 0..2*π, (1 - cos θ)*(ρ - t*cos θ)) = π*(2*ρ+t) := by
  have hc : IntervalIntegrable (fun θ => (ρ+t)*cos θ) volume 0 (2*π) :=
    (continuous_const.mul continuous_cos).intervalIntegrable _ _
  have hsq (a : ℝ) : IntervalIntegrable (fun θ => a*cos θ^2) volume 0 (2*π) :=
    (continuous_const.mul (continuous_cos.pow 2)).intervalIntegrable _ _
  constructor
  · rw [integral_sub intervalIntegral.intervalIntegrable_const (hsq _), integral_const,
      integral_const_mul, integral_cos_sq, sin_two_pi, sin_zero, smul_eq_mul]
    ring
  · have he : (fun θ : ℝ => (1 - cos θ)*(ρ - t*cos θ)) =
        (fun θ : ℝ => ρ - (ρ+t)*cos θ + t*cos θ^2) := by
      funext θ
      ring
    rw [he, integral_add (intervalIntegral.intervalIntegrable_const.sub hc) (hsq _),
      integral_sub intervalIntegral.intervalIntegrable_const hc, integral_const, integral_const_mul,
      integral_const_mul, integral_cos_sq, integral_cos, sin_two_pi, sin_zero, smul_eq_mul]
    ring

def semiMinor (t h x : ℝ) : ℝ := √((t+h*x)^2-t^2)
def eX (t h x θ : ℝ) : ℝ := (t+h*x)*cos θ
def eY (t h x θ : ℝ) : ℝ := semiMinor t h x*sin θ

theorem semiMinor_deriv {t h x : ℝ} (hb : 0 < (t+h*x)^2 - t^2) :
    HasDerivAt (semiMinor t h) (h*(t+h*x) / semiMinor t h x) x := by
  have hlin : HasDerivAt (fun y : ℝ => t + h*y) h x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul h).const_add t)
  have hsq : HasDerivAt (fun y : ℝ => (t+h*y)^2-t^2) (2*(t+h*x)*h) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((hlin.pow 2).sub_const (t^2))
  have H := hsq.sqrt hb.ne'
  unfold semiMinor
  convert H using 1
  ring

/-- Actual scalar partial derivatives of the elliptical coordinates in one
block, combined into their Jacobian determinant. -/
theorem actual_ellipse_jacobian {t h x : ℝ} (hb : 0 < (t+h*x)^2 - t^2) (θ : ℝ) :
    deriv (fun y => eX t h y θ) x * deriv (eY t h x) θ -
    deriv (eX t h x) θ * deriv (fun y => eY t h y θ) x =
      h * ((t+h*x)^2 - t^2 * cos θ ^ 2) / semiMinor t h x := by
  have hlin : HasDerivAt (fun y : ℝ => t + h*y) h x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul h).const_add t)
  have h₁ := (hlin.mul_const (cos θ)).deriv
  have h₂ := ((hasDerivAt_sin θ).const_mul (semiMinor t h x)).deriv
  have h₃ := ((hasDerivAt_cos θ).const_mul (t+h*x)).deriv
  have h₄ := ((semiMinor_deriv hb).mul_const (sin θ)).deriv
  unfold eX eY
  rw [h₁, h₂, h₃, h₄, mul_neg, ← neg_mul]
  exact ellipse_det (sqrt_pos.mpr hb) (sq_sqrt hb.le) θ

/-- Angular integration of the determinant from the four partial derivatives. -/
theorem integrated_ellipse_jacobian {t h x : ℝ} (hb : 0 < (t+h*x)^2 - t^2) :
    (∫ θ : ℝ in 0..2*π,
      deriv (fun y => eX t h y θ) x * deriv (eY t h x) θ -
      deriv (eX t h x) θ * deriv (fun y => eY t h y θ) x) =
      π*h*(2*(t+h*x)^2-t^2) / semiMinor t h x := by
  simp_rw [actual_ellipse_jacobian hb]
  rw [integral_div, integral_const_mul, (angular_integrals _ _).1]
  ring

/-- The angular integral for a single correction, retaining the original
quotient. Positivity of the focal distance justifies cancellation. -/
theorem integrated_correction {ρ t : ℝ} (ht : 0 ≤ t) (hρ : t < ρ) :
    (∫ θ : ℝ in 0..2*π,
       (ρ^2-t^2*cos θ^2) * ((1-cos θ)/(ρ+t*cos θ))) = π*(2*ρ+t) := by
  have he (θ : ℝ) : 0 < ρ + t*cos θ := by
    linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos θ) ht]
  have h (θ : ℝ) := angle_cancellation (he θ)
  simp_rw [h]
  exact (angular_integrals ρ t).2

/-- D denotes the unnormalised mass of the angular simplex, so that
2D/k is the mass of the radial simplex. This is the scalar simplification
after integrating the main term, conditional on the two integral values. -/
theorem coefficient_simplify {k : ℕ} (hk : 0 < k) {D : ℝ} (hd : 0 < D) (ω : ℝ) :
    ω*(2*√2)^k * (D / ((2*D/(k:ℝ))*((4*(k:ℝ)+2)/((k:ℝ)+2)))) *
      (2/(k:ℝ)) / (√2)^k = ω * (2:ℝ)^k * ((k:ℝ)+2) / (4*(k:ℝ)+2) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have h2 : 0 < √(2 : ℝ) := by positivity
  rw [mul_pow]
  field_simp

theorem four_dimensional_coefficient {D : ℝ} (hd : 0 < D) :
    (π^2 / 2)*(2*√2)^2 * (D / ((2*D/2)*((4*2+2)/(2+2)))) *
      (2/2) / (√2)^2 = 4*π^2 / 5 := by
  have h := coefficient_simplify (k := 2) (by decide) hd (π^2/2)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  ring

end Angular

section Normalization

open Real

theorem semiMinor_factor {t h x : ℝ} (ht : 0 < t) (hh : 0 < h) (hx : 0 < x) :
    semiMinor t h x = √h * √x * √t * √(2+h*x/t) := by
  have he : (t+h*x)^2-t^2 = h*x*t*(2+h*x/t) := by field_simp; ring
  rw [semiMinor, he, sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_mul hh.le]

theorem angular_numerator {t : ℝ} (ht : 0 < t) (h x : ℝ) :
    2*(t+h*x)^2-t^2 = t^2*(1+4*(h*x/t)+2*(h*x/t)^2) := by
  field_simp
  ring

/-- The exact normalization that gives A in the integrand. -/
theorem A_factor {t h x : ℝ} (ht : 0 < t) (hh : 0 < h) (hx : 0 < x) :
    π*h*(2*(t+h*x)^2-t^2) / semiMinor t h x =
      (π / √2) * √h * t * √t / √x * A (h*x/t) := by
  rw [A, semiMinor_factor ht hh hx, angular_numerator ht]
  have hu : 0 ≤ h*x/t := by positivity
  generalize h*x/t = u at *
  have hs : 0 < √(2 : ℝ) := by positivity
  have hhs : 0 < √h := by positivity
  have hts : 0 < √t := by positivity
  have hxs : 0 < √x := by positivity
  have h0 : 0 < √(2+u) := by positivity
  field_simp
  rw [sq_sqrt hh.le, sq_sqrt ht.le]

/-- The correction term changes one copy of A to x B. -/
theorem B_factor {t h x : ℝ} (ht : 0 < t) (hh : 0 < h) (hx : 0 < x) :
    A (h*x/t) * (t*x*(2*(t+h*x)+t) / (2*(t+h*x)^2-t^2)) =
      x * B (h*x/t) := by
  have he : 2*(t+h*x)+t = t*(3+2*(h*x/t)) := by field_simp; ring
  rw [A, B, he, angular_numerator ht]
  have hu : 0 ≤ h*x/t := by positivity
  generalize h*x/t = u at *
  have hp : 0 < 1+4*u+2*u^2 := by positivity
  have hs : 0 < √(2+u) := by positivity
  field_simp

end Normalization

section Integrand

variable {ι : Type*} [DecidableEq ι]

/-- The unweighted integrand of W in the direct Jacobian calculation. -/
def bracket (S : Finset ι) (x u : ι → ℝ) : ℝ :=
  (∏ i ∈ S, A (u i)) +
    ∑ i ∈ S, x i * B (u i) * ∏ j ∈ S.erase i, A (u j)

theorem A_product_lower {α : Type*} (T : Finset α) (u : α → ℝ)
    (hu : ∀ i ∈ T, 0 ≤ u i) : 1 ≤ ∏ i ∈ T, A (u i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (A_lower (hu a (Finset.mem_insert_self _ _)))
      (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi)))

theorem bracket_lower (S : Finset ι) (x u : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i)
    (hu : ∀ i ∈ S, 0 ≤ u i) :
    1 + 3 * (∑ i ∈ S, x i) ≤ bracket S x u := by
  have hA (T : Finset ι) (ht : T ⊆ S) : 1 ≤ ∏ j ∈ T, A (u j) :=
    A_product_lower T u (fun j hj => hu j (ht hj))
  rw [bracket, Finset.mul_sum]
  refine add_le_add (hA S (Finset.Subset.refl _)) (Finset.sum_le_sum ?_)
  intro i hi
  have hB := B_lower (hu i hi)
  rw [mul_comm (3:ℝ)]
  exact (mul_le_mul_of_nonneg_left hB (hx i hi)).trans
    (le_mul_of_one_le_right (mul_nonneg (hx i hi) (by linarith))
      (hA _ (Finset.erase_subset i S)))

/-- Uniform pointwise error for the whole bracket, including all correction
terms. Here x lies in the closed simplex and each ratio u lies in [0,1]. -/
theorem bracket_upper (S : Finset ι) (x u : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i)
    (hs : (∑ i ∈ S, x i) ≤ 1) (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1) :
    bracket S x u - (1 + 3 * (∑ i ∈ S, x i)) ≤ 8 * (7^S.card * ∑ i ∈ S, u i) := by
  let e : ℝ := 7^S.card * ∑ i ∈ S, u i
  have hn : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg (fun i hi => (hu i hi).1)
  have he : (∑ i ∈ S, u i) ≤ e :=
    le_mul_of_one_le_left hn (one_le_pow₀ (by norm_num))
  have hp : (∏ i ∈ S, A (u i)) - 1 ≤ e := (A_product_bounds S u hu).2
  have hsum : (∑ i ∈ S, x i * B (u i) * ∏ j ∈ S.erase i, A (u j)) ≤
      (∑ i ∈ S, x i) * (3+7*e) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hA := A_lower (hu i hi).1
    have hB := B_upper (hu i hi).1
    have hB' : B (u i) ≤ 5 := by linarith [(hu i hi).2]
    have hui : u i ≤ e :=
      (Finset.single_le_sum (f := u) (fun j hj => (hu j hj).1) hi).trans he
    have hP : 1 ≤ ∏ j ∈ S.erase i, A (u j) :=
      A_product_lower _ u (fun j hj => (hu j (Finset.mem_of_mem_erase hj)).1)
    have hP' : (∏ j ∈ S.erase i, A (u j)) - 1 ≤ e := by
      apply le_trans _ hp
      exact sub_le_sub (by
        exact (le_mul_of_one_le_right (by linarith : 0 ≤ ∏ j ∈ S.erase i, A (u j)) hA).trans_eq
          (Finset.prod_erase_mul _ _ hi)) (le_refl _)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hx i hi)
    linarith [mul_le_mul_of_nonneg_right hB' (sub_nonneg.mpr hP)]
  unfold bracket
  change _ ≤ 8 * e
  linarith [mul_le_mul_of_nonneg_right hs (hn.trans he)]

end Integrand

section Weight

open MeasureTheory

/-- Uniform relative error after integrating the pointwise bracket over
any simplex parametrisation. The measure can incorporate the Dirichlet
weight. Here r i is h/t_i. The two integrability assumptions and positivity
of the mass need to be checked for the chosen integration domain. -/
theorem reciprocal_weight_error {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (S : Finset ι) (x : α → ι → ℝ) (r : ι → ℝ) (μ : Measure α)
    (hx : ∀ a, ∀ i ∈ S, 0 ≤ x a i) (hs : ∀ a, (∑ i ∈ S, x a i) ≤ 1)
    (hr : ∀ i ∈ S, 0 ≤ r i)
    (h0 : Integrable (fun a => 1 + 3 * (∑ i ∈ S, x a i)) μ)
    (h1 : Integrable (fun a => bracket S (x a) (fun i => r i * x a i)) μ)
    (hpos : 0 < ∫ a, 1 + 3 * (∑ i ∈ S, x a i) ∂μ) :
    let W₀ := ∫ a, 1 + 3 * (∑ i ∈ S, x a i) ∂μ
    let W := ∫ a, bracket S (x a) (fun i => r i * x a i) ∂μ
    0 ≤ 1 - W₀ / W ∧ 1 - W₀ / W ≤ 8 * 7^S.card * ∑ i ∈ S, min 1 (r i) := by
  intro W₀ W
  let C : ℝ := 8 * 7^S.card
  let e : ℝ := C * ∑ i ∈ S, min 1 (r i)
  have he : 0 ≤ e := mul_nonneg (by unfold C; positivity)
    (Finset.sum_nonneg (fun i hi => le_min zero_le_one (hr i hi)))
  have hw : W₀ ≤ W := integral_mono h0 h1 fun a =>
    bracket_lower S _ _ (hx a) (fun i hi => mul_nonneg (hr i hi) (hx a i hi))
  have hw₀ : 0 < W₀ := hpos
  have hwp := hw₀.trans_le hw
  refine ⟨sub_nonneg.mpr ((div_le_one hwp).mpr hw), ?_⟩
  change 1 - W₀ / W ≤ e
  by_cases hall : ∀ i ∈ S, r i ≤ 1
  · have hb : W ≤ (1+e)*W₀ := by
      unfold W W₀
      rw [← integral_const_mul]
      apply integral_mono h1 (h0.const_mul (1+e))
      intro a
      dsimp
      have hu (i : ι) (hi : i ∈ S) : r i * x a i ≤ r i := by
        exact mul_le_of_le_one_right (hr i hi)
          ((Finset.single_le_sum (f := x a) (hx a) hi).trans (hs a))
      have hb := bracket_upper S (x a) (fun i => r i * x a i) (hx a) (hs a)
        (fun i hi => ⟨mul_nonneg (hr i hi) (hx a i hi), (hu i hi).trans (hall i hi)⟩)
      have her : C * (∑ i ∈ S, r i * x a i) ≤ e :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum
          (fun i hi => le_min ((hu i hi).trans (hall i hi)) (hu i hi))) (by unfold C; positivity)
      unfold C at her
      linarith [mul_nonneg he (Finset.sum_nonneg (hx a))]
    rw [sub_le_comm, le_div_iff₀ hwp]
    linarith [mul_le_mul_of_nonneg_left hw he]
  · push_neg at hall
    obtain ⟨i, hi, hi'⟩ := hall
    have hsum : 1 ≤ ∑ j ∈ S, min 1 (r j) :=
      (le_min le_rfl hi'.le).trans (Finset.single_le_sum
        (f := fun j => min 1 (r j)) (fun j hj => le_min zero_le_one (hr j hj)) hi)
    have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
    have hlarge : 1 ≤ e := one_le_mul_of_one_le_of_one_le hC hsum
    linarith [div_pos hw₀ hwp]

end Weight

end HilbertAudit.Density

end
