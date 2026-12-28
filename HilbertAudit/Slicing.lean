import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Geometric part of the volume calculation, valid for an arbitrary real normed
space and a point inside its norm unit ball. The only hypotheses on the
basepoint are carried by the proof hp. The two sections below are literal
sets of real parameters. No assertion about integrating their lengths is
used to prove the equivalences.
-/

noncomputable section
namespace HilbertAudit.Slicing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

def gap (p v : E) (s : ℝ) : ℝ := ‖s • p + v‖ - s

theorem gap_strictAnti (hp : ‖p‖ < 1) (v : E) : StrictAnti (gap p v) := by
  intro a b hab
  have h := norm_sub_norm_le (b • p + v) (a • p + v)
  rw [add_sub_add_right_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hab)] at h
  have hk := mul_lt_mul_of_pos_left hp (sub_pos.mpr hab)
  unfold gap
  linarith

/-- The root is obtained by the intermediate value theorem on a finite interval. -/
theorem root_exists (hp : ‖p‖ < 1) (v : E) : ∃ s : ℝ, gap p v s = 0 := by
  let M : ℝ := ‖v‖ / (1 - ‖p‖)
  have hd : 0 < 1 - ‖p‖ := sub_pos.mpr hp
  have hm : 0 ≤ M := div_nonneg (norm_nonneg _) hd.le
  have hm' : M * (1 - ‖p‖) = ‖v‖ := div_mul_cancel₀ _ hd.ne'
  have h₀ : 0 ≤ gap p v 0 := by simp [gap]
  have hM : gap p v M ≤ 0 := by
    have hx := norm_add_le (M • p) v
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm] at hx
    unfold gap
    linarith
  have hc : Continuous (gap p v) := by
    unfold gap
    exact ((continuous_id.smul continuous_const).add continuous_const).norm.sub continuous_id
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hm hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (gap p v M) (gap p v 0) from ⟨hM, h₀⟩)
  exact ⟨s, hs⟩

/-- Reciprocal exit time, normalized to be zero on the zero vector. -/
def gauge (hp : ‖p‖ < 1) (v : E) : ℝ := Classical.choose (root_exists hp v)

theorem gap_gauge (hp : ‖p‖ < 1) (v : E) : gap p v (gauge hp v) = 0 :=
  Classical.choose_spec (root_exists hp v)

theorem gauge_spec (hp : ‖p‖ < 1) (v : E) :
    ‖gauge hp v • p + v‖ = gauge hp v :=
  sub_eq_zero.mp (gap_gauge hp v)

theorem gauge_unique (hp : ‖p‖ < 1) (v : E) {s : ℝ} (hs : ‖s • p + v‖ = s) :
    gauge hp v = s :=
  (gap_strictAnti hp v).injective ((gap_gauge hp v).trans (sub_eq_zero.mpr hs).symm)

theorem gauge_lt_iff (hp : ‖p‖ < 1) (v : E) (s : ℝ) :
    gauge hp v < s ↔ ‖s • p + v‖ < s := by
  rw [← (gap_strictAnti hp v).lt_iff_gt, gap_gauge]
  exact sub_neg

theorem gauge_nonneg (hp : ‖p‖ < 1) (v : E) : 0 ≤ gauge hp v :=
  (gauge_spec hp v) ▸ norm_nonneg (gauge hp v • p + v)

@[simp] theorem gauge_zero (hp : ‖p‖ < 1) : gauge hp (0 : E) = 0 :=
  gauge_unique hp 0 (by simp)

theorem gauge_pos (hp : ‖p‖ < 1) {v : E} (hv : v ≠ 0) : 0 < gauge hp v := by
  refine lt_of_le_of_ne (gauge_nonneg hp v) ?_
  intro h
  have e := gauge_spec hp v
  rw [← h, zero_smul, zero_add, norm_eq_zero] at e
  exact hv e

theorem exit_point (hp : ‖p‖ < 1) {v : E} (hv : v ≠ 0) :
    ‖p + (gauge hp v)⁻¹ • v‖ = 1 := by
  let a := gauge hp v
  have ha : 0 < a := gauge_pos hp hv
  have e : a • (p + a⁻¹ • v) = a • p + v := by
    rw [smul_add, smul_inv_smul₀ ha.ne']
  have h : ‖a • p + v‖ = a := gauge_spec hp v
  rw [← e, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h
  exact mul_left_cancel₀ ha.ne' (h.trans (mul_one a).symm)

theorem gauge_smul (hp : ‖p‖ < 1) (v : E) {r : ℝ} (hr : 0 ≤ r) :
    gauge hp (r • v) = r * gauge hp v := by
  apply gauge_unique
  rw [mul_smul, ← smul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, gauge_spec]

def tangentBall (hp : ‖p‖ < 1) : Set E := {v | gauge hp v + gauge hp (-v) < 2}

def lens (p : E) : Set E := {w | ‖p + w‖ + ‖p - w‖ < 2}

def fiber (p w : E) : Set ℝ := {t | ‖p + w‖ < 1 + t ∧ ‖p - w‖ < 1 - t}

/-- Linear shear written as an explicit equivalence. -/
def shear (p : E) : (E × ℝ) ≃ (E × ℝ) where
  toFun z := (z.1 - z.2 • p, z.2)
  invFun z := (z.1 + z.2 • p, z.2)
  left_inv z := by simp
  right_inv z := by simp

def shearedFiber (p v : E) : Set ℝ := {t | t ∈ fiber p ((shear p).symm (v,t)).1}

omit [NormedSpace ℝ E] in
theorem fiber_interval (p w : E) :
    fiber p w = Set.Ioo (‖p + w‖ - 1) (1 - ‖p - w‖) := by
  ext t
  change (‖p + w‖ < 1 + t ∧ ‖p - w‖ < 1 - t) ↔
    (‖p + w‖ - 1 < t ∧ t < 1 - ‖p - w‖)
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

theorem shearedFiber_interval (hp : ‖p‖ < 1) (v : E) :
    shearedFiber p v = Set.Ioo (gauge hp v - 1) (1 - gauge hp (-v)) := by
  ext t
  change (‖p + (v + t • p)‖ < 1 + t ∧ ‖p - (v + t • p)‖ < 1 - t) ↔
    (gauge hp v - 1 < t ∧ t < 1 - gauge hp (-v))
  have h₁ : p + (v + t • p) = (1+t) • p + v := by rw [add_smul, one_smul]; abel
  have h₂ : p - (v + t • p) = (1-t) • p + (-v) := by rw [sub_smul, one_smul]; abel
  rw [h₁, h₂, ← gauge_lt_iff hp, ← gauge_lt_iff hp]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

omit [NormedSpace ℝ E] in
theorem fiber_nonempty_iff (p w : E) : (fiber p w).Nonempty ↔ w ∈ lens p := by
  rw [fiber_interval, Set.nonempty_Ioo]
  change _ ↔ ‖p + w‖ + ‖p - w‖ < 2
  constructor <;> intro h <;> linarith

theorem shearedFiber_nonempty_iff (hp : ‖p‖ < 1) (v : E) :
    (shearedFiber p v).Nonempty ↔ v ∈ tangentBall hp := by
  rw [shearedFiber_interval hp, Set.nonempty_Ioo]
  change _ ↔ gauge hp v + gauge hp (-v) < 2
  constructor <;> intro h <;> linarith

omit [NormedSpace ℝ E] in
/-- The real length of the first interval, including the empty case. -/
theorem fiber_diam (p w : E) :
    Metric.diam (fiber p w) = max (2 - (‖p + w‖ + ‖p - w‖)) 0 := by
  rw [fiber_interval, Metric.diam, Real.ediam_Ioo, ENNReal.toReal_ofReal']
  congr 1
  ring

/-- The real length of the second interval, including the empty case. -/
theorem shearedFiber_diam (hp : ‖p‖ < 1) (v : E) :
    Metric.diam (shearedFiber p v) = max (2 - (gauge hp v + gauge hp (-v))) 0 := by
  rw [shearedFiber_interval hp, Metric.diam, Real.ediam_Ioo, ENNReal.toReal_ofReal']
  congr 1
  ring

def tangent (hp : ‖p‖ < 1) (v : E) : ℝ := (gauge hp v + gauge hp (-v)) / 2

theorem tangent_smul (hp : ‖p‖ < 1) (v : E) {r : ℝ} (hr : 0 ≤ r) :
    tangent hp (r • v) = r * tangent hp v := by
  unfold tangent
  rw [← smul_neg, gauge_smul hp v hr, gauge_smul hp (-v) hr]
  ring

theorem tangent_lt_one (hp : ‖p‖ < 1) (v : E) :
    tangent hp v < 1 ↔ v ∈ tangentBall hp := by
  change (gauge hp v + gauge hp (-v)) / 2 < 1 ↔ gauge hp v + gauge hp (-v) < 2
  constructor <;> intro h <;> linarith

/-- The Hilbert tangent norm has homothetic sublevel sets. -/
theorem radial_image (hp : ‖p‖ < 1) {r : ℝ} (hr : 0 < r) :
    {v : E | tangent hp v < r} = (fun v : E => r • v) '' tangentBall hp := by
  ext v
  constructor
  · intro hv
    refine ⟨r⁻¹ • v, (tangent_lt_one hp _).mp ?_, smul_inv_smul₀ hr.ne' v⟩
    rw [tangent_smul hp v (inv_pos.mpr hr).le, inv_mul_lt_iff₀ hr, mul_one]
    exact hv
  · rintro ⟨w,hw,rfl⟩
    change tangent hp (r • w) < r
    rw [tangent_smul hp w hr.le]
    simpa using mul_lt_mul_of_pos_left ((tangent_lt_one hp w).mpr hw) hr

/-- Superlevel sets of the real interval width used in the layer-cake argument. -/
theorem width_levels (hp : ‖p‖ < 1) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    {v : E | 2 * u < Metric.diam (shearedFiber p v)} =
      (fun v : E => (1 - u) • v) '' tangentBall hp := by
  rw [← radial_image hp (sub_pos.mpr hu')]
  ext v
  change 2 * u < Metric.diam (shearedFiber p v) ↔ tangent hp v < 1 - u
  rw [shearedFiber_diam hp, lt_max_iff]
  unfold tangent
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    exact Or.inl (by linarith)

theorem gauge_le_iff (hp : ‖p‖ < 1) (v : E) (s : ℝ) :
    gauge hp v ≤ s ↔ ‖s • p + v‖ ≤ s := by
  rw [← (gap_strictAnti hp v).le_iff_ge, gap_gauge]
  exact sub_nonpos

theorem gauge_subadditive (hp : ‖p‖ < 1) (v w : E) :
    gauge hp (v + w) ≤ gauge hp v + gauge hp w := by
  apply (gauge_le_iff hp _ _).mpr
  rw [add_smul, add_add_add_comm]
  exact (norm_add_le _ _).trans (by rw [gauge_spec, gauge_spec])

theorem gauge_bounds (hp : ‖p‖ < 1) (v : E) :
    ‖v‖ ≤ (1 + ‖p‖) * gauge hp v ∧ (1 - ‖p‖) * gauge hp v ≤ ‖v‖ := by
  have h := norm_add_le (gauge hp v • p) v
  have h' := norm_sub_le (gauge hp v • p + v) (gauge hp v • p)
  rw [gauge_spec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (gauge_nonneg hp v)] at h
  rw [add_sub_cancel_left, gauge_spec, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (gauge_nonneg hp v)] at h'
  constructor <;> linarith

theorem gauge_lipschitz (hp : ‖p‖ < 1) :
    LipschitzWith ⟨(1 - ‖p‖)⁻¹, (inv_pos.mpr (sub_pos.mpr hp)).le⟩ (gauge hp) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro v w
  rw [Real.dist_eq, dist_eq_norm]
  change |gauge hp v - gauge hp w| ≤ (1 - ‖p‖)⁻¹ * ‖v - w‖
  rw [le_inv_mul_iff₀ (sub_pos.mpr hp), ← abs_of_pos (sub_pos.mpr hp), ← abs_mul, abs_le]
  have h := gauge_subadditive hp (v - w) w
  have h' := gauge_subadditive hp (w - v) v
  rw [sub_add_cancel] at h h'
  have h₁ := mul_le_mul_of_nonneg_left h (sub_pos.mpr hp).le
  have h₂ := mul_le_mul_of_nonneg_left h' (sub_pos.mpr hp).le
  have h₃ := (gauge_bounds hp (v - w)).2
  have h₄ := (gauge_bounds hp (w - v)).2
  rw [norm_sub_rev] at h₄
  constructor <;> linarith

theorem tangent_continuous (hp : ‖p‖ < 1) : Continuous (tangent hp) :=
  ((gauge_lipschitz hp).continuous.add
    ((gauge_lipschitz hp).continuous.comp continuous_neg)).div_const 2

theorem tangentBall_open (hp : ‖p‖ < 1) : IsOpen (tangentBall hp) := by
  have h : tangentBall hp = {v : E | tangent hp v < 1} :=
    Set.ext (fun v => (tangent_lt_one hp v).symm)
  rw [h]
  exact isOpen_lt (tangent_continuous hp) continuous_const

end HilbertAudit.Slicing
end
