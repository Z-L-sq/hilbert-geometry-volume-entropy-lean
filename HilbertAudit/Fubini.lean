import HilbertAudit.Slicing
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Set Module
open scoped ENNReal Pointwise
namespace HilbertAudit.Slicing

/-! Tonelli, a shear by translation on each horizontal slice, and the
layer-cake integral in an arbitrary finite-dimensional norm ball. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : E}

/-- Swapping the integration order makes the shear a translation. -/
theorem fubini_shear (p : E) :
    (∫⁻ w, volume (fiber p w) ∂μ) = ∫⁻ v, volume (shearedFiber p v) ∂μ := by
  let S : Set (E × ℝ) := {z | z.2 ∈ fiber p z.1}
  let T : Set (E × ℝ) := (shear p).symm ⁻¹' S
  have hs : MeasurableSet S := by
    have hop : IsOpen S := by
      exact (isOpen_lt (continuous_const.add continuous_fst).norm
        (continuous_const.add continuous_snd)).inter
          (isOpen_lt (continuous_const.sub continuous_fst).norm
            (continuous_const.sub continuous_snd))
    exact hop.measurableSet
  have ht : MeasurableSet T := by
    have hc : Continuous (shear p).symm :=
      (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_snd
    exact hc.measurable hs
  have eq : μ.prod volume S = μ.prod volume T := by
    rw [Measure.prod_apply_symm hs, Measure.prod_apply_symm ht]
    apply lintegral_congr
    intro t
    exact (measure_preimage_add_right μ (t • p) ((fun x => (x,t)) ⁻¹' S)).symm
  rw [Measure.prod_apply hs, Measure.prod_apply ht] at eq
  exact eq

/-- The integral of the two-focus deficit equals the radial deficit integral. -/
theorem deficit_integrals (hp : ‖p‖ < 1) :
    (∫⁻ w, ENNReal.ofReal (1 - (‖p+w‖ + ‖p-w‖)/2) ∂μ) =
    ∫⁻ v, ENNReal.ofReal (1 - tangent hp v) ∂μ := by
  have h := fubini_shear μ p
  have f (w : E) : volume (fiber p w) =
      ENNReal.ofReal 2 * ENNReal.ofReal (1 - (‖p+w‖+‖p-w‖)/2) := by
    rw [fiber_interval, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have g (v : E) : volume (shearedFiber p v) =
      ENNReal.ofReal 2 * ENNReal.ofReal (1 - tangent hp v) := by
    rw [shearedFiber_interval hp, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    unfold tangent
    congr 1
    ring
  simp_rw [f, g] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact (ENNReal.mul_right_inj (by norm_num : ENNReal.ofReal 2 ≠ 0)
      ENNReal.ofReal_ne_top).mp h

/-- Elementary integral of the layer measure, independent of the geometry. -/
theorem radial_power (n : ℕ) :
    (∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal ((1 - u)^n)) =
    ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hi : IntegrableOn (fun u : ℝ => (1-u)^n) (Ioc 0 1) :=
    ((continuous_const.sub continuous_id).pow n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun u : ℝ => (1-u)^n) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with u hu
    exact pow_nonneg (sub_nonneg.mpr hu.2) n
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) (1 : ℝ)]
  simp [integral_pow]

/-- The level sets below height one are homothetic copies of the unit ball. -/
theorem radial_level (hp : ‖p‖ < 1) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    μ {v : E | u < max (1 - tangent hp v) 0} =
    ENNReal.ofReal ((1-u) ^ finrank ℝ E) * μ (tangentBall hp) := by
  have eq : {v : E | u < max (1 - tangent hp v) 0} =
      {v : E | tangent hp v < 1-u} := by
    ext v
    simp only [mem_setOf, lt_max_iff, not_lt_of_ge hu, or_false]
    constructor <;> intro h <;> linarith
  rw [eq, radial_image hp (sub_pos.mpr hu')]
  exact Measure.addHaar_smul_of_nonneg μ (sub_nonneg.mpr hu'.le) _

/-- Layer-cake integral of the radial deficit, with the exact dimension factor. -/
theorem radial_deficit (hp : ‖p‖ < 1) :
    (∫⁻ v, ENNReal.ofReal (1 - tangent hp v) ∂μ) =
      ENNReal.ofReal (1 / ((finrank ℝ E : ℝ) + 1)) * μ (tangentBall hp) := by
  let f (v : E) := max (1 - tangent hp v) 0
  have hf : Continuous f :=
    (continuous_const.sub (tangent_continuous hp)).max continuous_const
  have hn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall (fun v => le_max_right _ _)
  let g (u : ℝ) := ENNReal.ofReal ((1-u) ^ finrank ℝ E) * μ (tangentBall hp)
  calc
    _ = ∫⁻ v, ENNReal.ofReal (f v) ∂μ := by
      apply lintegral_congr
      intro v
      simp [f]
    _ = ∫⁻ u in Ioi 0, μ {v : E | u < f v} :=
      lintegral_eq_lintegral_meas_lt μ hn hf.measurable.aemeasurable
    _ = ∫⁻ u in Ioi 0, (Iio 1).indicator g u := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      change 0 < u at hu
      by_cases h : u < 1
      · rw [indicator_of_mem (show u ∈ Iio (1:ℝ) from h)]
        exact radial_level μ hp hu.le h
      · rw [indicator_of_notMem (show u ∉ Iio (1:ℝ) from h)]
        have he : {v : E | u < f v} = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro v
          change ¬ u < max (1 - tangent hp v) 0
          apply not_lt.mpr
          refine max_le ?_ hu.le
          unfold tangent
          linarith [gauge_nonneg hp v, gauge_nonneg hp (-v)]
        change μ {v : E | u < f v} = 0
        rw [he, measure_empty]
    _ = ∫⁻ u in Ioo 0 1, g u := by
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi]
    _ = _ := by
      unfold g
      have hm : Measurable (fun u : ℝ => ENNReal.ofReal ((1-u) ^ finrank ℝ E)) :=
        ((continuous_const.sub continuous_id).pow (finrank ℝ E)).measurable.ennreal_ofReal
      rw [lintegral_mul_const _ hm, radial_power]

/-- Exact Busemann tangent unit ball volume in any finite-dimensional real normed
space. The integral is in extended nonnegative reals, so ofReal clips a
negative deficit at zero. No smoothness or strict convexity is assumed. -/
theorem tangentBall_volume (hp : ‖p‖ < 1) :
    μ (tangentBall hp) = ENNReal.ofReal ((finrank ℝ E : ℝ) + 1) *
      ∫⁻ w, ENNReal.ofReal (1 - (‖p+w‖ + ‖p-w‖)/2) ∂μ := by
  rw [deficit_integrals μ hp, radial_deficit μ hp, ← mul_assoc, ← ENNReal.ofReal_mul]
  · rw [mul_one_div_cancel (by positivity : ((finrank ℝ E : ℝ) + 1) ≠ 0),
      ENNReal.ofReal_one, one_mul]
  · positivity

/-- The clipped deficit vanishes outside the closed norm unit ball. -/
def clippedDeficit (p w : E) := max (1 - (‖p+w‖ + ‖p-w‖)/2) 0

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem clippedDeficit_continuous (p : E) : Continuous (clippedDeficit p) := by
  unfold clippedDeficit
  exact (continuous_const.sub (((continuous_const.add continuous_id).norm.add
    (continuous_const.sub continuous_id).norm).div_const 2)).max continuous_const

theorem clippedDeficit_integrable (p : E) : Integrable (clippedDeficit p) μ := by
  apply (clippedDeficit_continuous p).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1)
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  have hn := norm_sub_le (p+w) (p-w)
  rw [show (p+w)-(p-w) = w+w by abel, ← two_smul ℝ w, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hn
  apply hw
  unfold clippedDeficit
  exact max_eq_right (by linarith)

/-- The same identity as an ordinary real-valued Haar integral. -/
theorem tangentBall_real_volume (hp : ‖p‖ < 1) :
    μ.real (tangentBall hp) = ((finrank ℝ E : ℝ) + 1) * ∫ w, clippedDeficit p w ∂μ := by
  have hn : 0 ≤ᵐ[μ] clippedDeficit p := Filter.Eventually.of_forall (fun _ => le_max_right _ _)
  rw [measureReal_def, tangentBall_volume μ hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),
    integral_eq_lintegral_of_nonneg_ae hn (clippedDeficit_integrable μ p).aestronglyMeasurable]
  simp [clippedDeficit]

end HilbertAudit.Slicing
end
