import HilbertAudit.Upper
import HilbertAudit.Concrete

/-! Fully discharged separation, with actual limits in every even dimension.
The counts are natural minima over finite generating sets and over families of
half-spaces with right side 1. No external flag or entropy theorem is assumed. -/
open Filter Topology HilbertAudit.Exponents HilbertAudit.Grid HilbertAudit.Concrete
namespace HilbertAudit

theorem disk_limits (k : ℕ) (hk : 0 < k) :
    Tendsto (score (vertices k)) small (𝓝 (1 / 2)) ∧
    Tendsto (score (facets k)) small (𝓝 ((k : ℝ) / 2)) :=
  concrete_limits k hk (vertex_upper k) (cut_upper k)

theorem disk_exponents (k : ℕ) (hk : 0 < k) :
    exponent (vertices k) = 1 / 2 ∧ exponent (facets k) = (k : ℝ) / 2 :=
  concrete_exponents k hk (vertex_upper k) (cut_upper k)

theorem two_disk_separation :
    exponent (vertices 2) = 1 / 2 ∧ exponent (facets 2) = 1 ∧
    exponent (vertices 2) < exponent (facets 2) :=
  four_dimensional_gap (vertex_upper 2) (cut_upper 2)

theorem factor_is_attained (k : ℕ) (hk : 0 < k) :
    exponent (facets k) = (k : ℝ) * exponent (vertices k) ∧
    ∀ c : ℝ, exponent (facets k) ≤ c * exponent (vertices k) → (k : ℝ) ≤ c := by
  obtain ⟨h₁,h₂⟩ := disk_exponents k hk
  rw [h₁,h₂]
  constructor
  · ring
  · intro c h
    linarith

/-- The only remaining inputs here are inequalities for the minimum flag
count (from finite polytope theory) and the flagged entropy theorem.
In particular none of the two concrete exponents is assumed. -/
theorem disk_entropy_from_flags (k : ℕ) (hk : 0 < k)
    (F : ℝ → ℝ) {C E : ℝ} (hC : 0 < C)
    (hlo : ∀ᶠ ε in small, facets k ε ≤ F ε)
    (hhi : ∀ᶠ ε in small, F ε ≤ C * (vertices k ε)^k)
    (hVW : E = 2 * exponent F) :
    Tendsto (score F) small (𝓝 ((k : ℝ)/2)) ∧ E = (k : ℝ) ∧
    E = 2 * (k : ℝ) * exponent (vertices k) := by
  obtain ⟨hv,hh⟩ := disk_limits k hk
  have h₀ : ∀ᶠ ε in small, 0 < facets k ε := by
    have hpos := hh.eventually (lt_mem_nhds (show (0:ℝ) < (k:ℝ)/2 by positivity))
    filter_upwards [hpos] with ε he
    change 0 < score (facets k) ε at he
    have hne : facets k ε ≠ 0 := by intro hz; simp [score,hz] at he
    exact lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
  have low : ∀ᶠ ε in small, score (facets k) ε ≤ score F ε := by
    filter_upwards [hlo,h₀,scale_pos] with ε h hp hs
    exact div_le_div_of_nonneg_right (Real.log_le_log hp h) hs.le
  have high : ∀ᶠ ε in small, score F ε ≤ Real.log C / scale ε + (k:ℝ)*score (vertices k) ε := by
    filter_upwards [hlo,hhi,h₀,scale_pos] with ε h₁ h₂ hp hs
    have hf := hp.trans_le h₁
    have hn : (vertices k ε)^k ≠ 0 := by
      intro h
      rw [h,mul_zero] at h₂
      exact hf.not_ge h₂
    have ht := div_le_div_of_nonneg_right (Real.log_le_log hf h₂) hs.le
    rw [Real.log_mul hC.ne' hn,Real.log_pow,add_div,mul_div_assoc] at ht
    exact ht
  have htop := (const_term C).add (hv.const_mul (k:ℝ))
  rw [zero_add, show (k:ℝ)*(1/2) = (k:ℝ)/2 by ring] at htop
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le' hh htop low high
  refine ⟨h,?_⟩
  unfold exponent at *
  rw [hVW,h.liminf_eq,hv.liminf_eq]
  constructor <;> ring

end HilbertAudit
