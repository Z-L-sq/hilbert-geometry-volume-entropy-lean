import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Topology
noncomputable section
namespace HilbertAudit.Exponents

/-!
The limit is taken over *all* positive real errors tending to zero.
The ambient type α, the admissibility relation and the counting functions below
are parameters. No construction or classification of polytopes is assumed in
the analysis. The geometric inequalities and the entropy formula are inputs
to the theorems that use them.
-/

abbrev small : Filter ℝ := 𝓝[>] (0 : ℝ)

def scale (ε : ℝ) : ℝ := Real.log ε⁻¹

def score (N : ℝ → ℝ) (ε : ℝ) : ℝ := Real.log (N ε) / scale ε

def exponent (N : ℝ → ℝ) : ℝ := liminf (score N) small

/-- Finiteness condition for the real-valued liminf. -/
def Controlled (N : ℝ → ℝ) : Prop :=
  (∀ᶠ ε in small, 1 ≤ N ε) ∧ ∃ b : ℝ, ∀ᶠ ε in small, score N ε ≤ b

theorem scale_top : Tendsto scale small atTop := by
  have e : scale = Neg.neg ∘ Real.log := funext fun ε => Real.log_inv ε
  rw [e]
  exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem scale_pos : ∀ᶠ ε in small, 0 < scale ε :=
  scale_top.eventually (eventually_gt_atTop 0)

theorem const_term (c : ℝ) :
    Tendsto (fun ε => Real.log c / scale ε) small (𝓝 0) :=
  tendsto_const_nhds.div_atTop scale_top

variable {f g : ℝ → ℝ} {C : ℝ} {n : ℕ}

theorem score_bound (hf : ∀ᶠ ε in small, 1 ≤ f ε)
    (hg : ∀ᶠ ε in small, 1 ≤ g ε)
    (hC : 0 < C) (h : ∀ᶠ ε in small, f ε ≤ C * g ε ^ n) :
    ∀ᶠ ε in small, score f ε ≤ Real.log C / scale ε + (n : ℝ) * score g ε := by
  filter_upwards [hf, hg, h, scale_pos] with ε h₁ h₂ h₃ hs
  have hp : 0 < g ε := lt_of_lt_of_le zero_lt_one h₂
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one h₁) h₃
  rw [Real.log_mul hC.ne' (pow_ne_zero _ hp.ne'), Real.log_pow] at hlog
  unfold score
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hlog hs.le

/-- This comparison does not assume simultaneous convergence of two scores. -/
theorem compare_power (hf : ∀ᶠ ε in small, 1 ≤ f ε)
    (hg : Controlled g) (hC : 0 < C) (hn : 0 < n)
    (h : ∀ᶠ ε in small, f ε ≤ C * g ε ^ n) :
    exponent f ≤ (n : ℝ) * exponent g := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfg := score_bound hf hg.1 hC h
  have hl : ∀ᶠ ε in small, 0 ≤ score f ε := by
    filter_upwards [hf, scale_pos] with ε h₁ hs
    exact div_nonneg (Real.log_nonneg h₁) hs.le
  obtain ⟨_, hub⟩ := hg.2
  by_contra! hbad
  obtain ⟨b, hb, hb'⟩ := exists_between hbad
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have hlb := eventually_lt_of_lt_liminf hb' (isBoundedUnder_of_eventually_ge hl)
  have hfreq : ∃ᶠ ε in small, score g ε < a / (n : ℝ) :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_eventually_le small hub)
      ((lt_div_iff₀ hn').2 (by rw [mul_comm]; exact ha))
  have hsmall := (const_term C).eventually_lt_const (sub_pos.mpr hab)
  obtain ⟨ε, hε, hstep, hlow, htol⟩ :=
    (hfreq.and_eventually (hfg.and (hlb.and hsmall))).exists
  have hupper := (lt_div_iff₀ hn').mp hε
  linarith

theorem compare_linear (hf : ∀ᶠ ε in small, 1 ≤ f ε)
    (hg : Controlled g) (hC : 0 < C) (h : ∀ᶠ ε in small, f ε ≤ C * g ε) :
    exponent f ≤ exponent g := by
  simpa using compare_power hf hg hC (n := 1) (by decide) (by simpa using h)

/-- At every sufficiently small error the minimum is attained. For a convex
body one takes α to consist of full-dimensional polytopes and 'fits ε P' to
mean that the Euclidean Hausdorff distance is at most ε. -/
structure Count {α : Type*} (fits : ℝ → α → Prop) where
  raw : α → ℝ
  N : ℝ → ℝ
  attained : ∀ᶠ ε in small, IsLeast (raw '' {P | fits ε P}) (N ε)
  controlled : Controlled N

variable {α : Type*} {fits : ℝ → α → Prop}

/-- Use a minimizer of Y only. The minimizer of X may be a different polytope. -/
theorem minima (X Y : Count fits) {φ : ℝ → ℝ} (h : ∀ P, X.raw P ≤ φ (Y.raw P)) :
    ∀ᶠ ε in small, X.N ε ≤ φ (Y.N ε) := by
  filter_upwards [X.attained, Y.attained] with ε hX hY
  obtain ⟨P, hP, heq⟩ := hY.1
  rw [← heq]
  exact (hX.2 ⟨P, hP, rfl⟩).trans (h P)

theorem linear_counts (X Y : Count fits) (hC : 0 < C)
    (h : ∀ P, X.raw P ≤ C * Y.raw P) : exponent X.N ≤ exponent Y.N :=
  compare_linear X.controlled.1 Y.controlled hC
    (minima X Y (φ := fun x => C * x) h)

theorem power_counts (X Y : Count fits) (hC : 0 < C) (hn : 0 < n)
    (h : ∀ P, X.raw P ≤ C * Y.raw P ^ n) : exponent X.N ≤ (n : ℝ) * exponent Y.N :=
  compare_power X.controlled.1 Y.controlled hC hn
    (minima X Y (φ := fun x => C * x ^ n) h)

theorem monotone_counts (X Y : Count fits)
    (h : ∀ P, X.raw P ≤ Y.raw P) : exponent X.N ≤ exponent Y.N :=
  linear_counts X Y zero_lt_one (by simpa using h)

/-- Four-dimensional equality from the two finite combinatorial estimates. -/
theorem four_dimensional (F T : Count fits)
    (hFT : ∀ P, F.raw P ≤ 24 * T.raw P)
    (hTF : ∀ P, T.raw P ≤ 5 * F.raw P) :
    exponent T.N = exponent F.N :=
  le_antisymm (linear_counts T F (by norm_num : (0 : ℝ) < 5) hTF)
    (linear_counts F T (by norm_num : (0 : ℝ) < 24) hFT)

/-- Universal bound given flag extension, the flag upper bound theorem with
its polar version, and the Vernicos–Walsh lower entropy formula. -/
theorem entropy_comparison (V H F : Count fits) {d : ℕ} (hd : 2 ≤ d)
    {Cv Ch E : ℝ} (hCv : 0 < Cv) (hCh : 0 < Ch)
    (hv : ∀ P, V.raw P ≤ F.raw P) (hh : ∀ P, H.raw P ≤ F.raw P)
    (hfv : ∀ P, F.raw P ≤ Cv * V.raw P ^ (d / 2))
    (hfh : ∀ P, F.raw P ≤ Ch * H.raw P ^ (d / 2))
    (hVW : E = 2 * exponent F.N) :
    2 * max (exponent V.N) (exponent H.N) ≤ E ∧
    E ≤ 2 * (↑(d / 2) : ℝ) * min (exponent V.N) (exponent H.N) := by
  have hn : 0 < d / 2 := by omega
  rw [hVW, mul_assoc, mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  constructor
  · exact mul_le_mul_of_nonneg_left
      (max_le (monotone_counts V F hv) (monotone_counts H F hh)) (by norm_num)
  · exact mul_le_mul_of_nonneg_left
      (le_min (power_counts F V hCv hn hfv) (power_counts F H hCh hn hfh)) (by norm_num)

/-! For a half-integer power it is convenient to square the counts first.
The positive constants in the estimates need not be sharp. -/

def PowerLower (N : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in small, c * (ε⁻¹) ^ k ≤ N ε ^ 2

def PowerUpper (N : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in small, N ε ^ 2 ≤ C * (ε⁻¹) ^ k

def envelope (c : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  (Real.log c / scale ε + k) / 2

theorem envelope_limit (c : ℝ) (k : ℕ) :
    Tendsto (envelope c k) small (𝓝 ((k : ℝ) / 2)) := by
  simpa only [envelope, zero_add] using ((const_term c).add_const (k : ℝ)).div_const 2

theorem log_normalize {c ε : ℝ} (k : ℕ) (hc : 0 < c) (he : 0 < ε)
    (hs : 0 < scale ε) :
    Real.log (c * (ε⁻¹) ^ k) / scale ε = 2 * envelope c k ε := by
  rw [Real.log_mul hc.ne' (pow_ne_zero _ (inv_pos.mpr he).ne'), Real.log_pow,
    add_div, mul_div_assoc]
  change Real.log c / scale ε + (k : ℝ) * (scale ε / scale ε) = _
  rw [div_self hs.ne']
  unfold envelope
  ring

theorem lower_envelope (h : PowerLower f n) :
    ∃ c, ∀ᶠ ε in small, envelope c n ε ≤ score f ε := by
  obtain ⟨c, hc, hlow⟩ := h
  refine ⟨c, ?_⟩
  have he : ∀ᶠ ε in small, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hlow, he, scale_pos] with ε h₁ he' hs
  have hlog := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) h₁) hs.le
  rw [log_normalize n hc he' hs, Real.log_pow, mul_div_assoc] at hlog
  unfold score
  norm_num at hlog
  linarith

theorem upper_envelope (hf : ∀ᶠ ε in small, 1 ≤ f ε) (h : PowerUpper f n) :
    ∃ C, ∀ᶠ ε in small, score f ε ≤ envelope C n ε := by
  obtain ⟨c, hc, hupp⟩ := h
  refine ⟨c, ?_⟩
  have he : ∀ᶠ ε in small, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hupp, he, scale_pos, hf] with ε h₁ he' hs hpos
  have hp := lt_of_lt_of_le zero_lt_one hpos
  have hlog := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) h₁) hs.le
  rw [log_normalize n hc he' hs, Real.log_pow, mul_div_assoc] at hlog
  unfold score
  norm_num at hlog
  linarith

/-- A polynomial count bound gives the required finiteness condition. -/
theorem controlled_of_upper (hf : ∀ᶠ ε in small, 1 ≤ f ε) (hu : PowerUpper f n) :
    Controlled f := by
  obtain ⟨c, hc⟩ := upper_envelope hf hu
  refine ⟨hf, n / 2 + (1 : ℝ), ?_⟩
  filter_upwards [hc, (envelope_limit c n).eventually_lt_const
    (lt_add_one ((n : ℝ) / 2))] with ε h₁ h₂
  exact h₁.trans h₂.le

theorem power_limit (hf : ∀ᶠ ε in small, 1 ≤ f ε) (hl : PowerLower f n)
    (hu : PowerUpper f n) : Tendsto (score f) small (𝓝 ((n : ℝ) / 2)) := by
  obtain ⟨c, hc⟩ := lower_envelope hl
  obtain ⟨C, hC'⟩ := upper_envelope hf hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (envelope_limit c n) (envelope_limit C n) hc hC'

/-- Only two one-sided estimates for the example are needed. Upper vertex
and lower facet bounds force actual limits for all three scores. -/
theorem sharp_limits (V H F : Count fits) {k : ℕ} (hk : 0 < k)
    (hV : PowerUpper V.N 1) (hH : PowerLower H.N k)
    (hh : ∀ P, H.raw P ≤ F.raw P) (hC : 0 < C)
    (hfv : ∀ P, F.raw P ≤ C * V.raw P ^ k) :
    Tendsto (score V.N) small (𝓝 (1 / 2)) ∧
    Tendsto (score H.N) small (𝓝 ((k : ℝ) / 2)) ∧
    Tendsto (score F.N) small (𝓝 ((k : ℝ) / 2)) := by
  obtain ⟨c, hl⟩ := lower_envelope hH
  obtain ⟨B, hu⟩ := upper_envelope V.controlled.1 hV
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hHF : ∀ᶠ ε in small, score H.N ε ≤ score F.N ε := by
    filter_upwards [minima H F (φ := id) hh, H.controlled.1, scale_pos] with ε h h₁ hs
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one h₁) h) hs.le
  have hFV := score_bound F.controlled.1 V.controlled.1 hC
    (minima F V (φ := fun x => C * x ^ k) hfv)
  have hlimV : Tendsto (score V.N) small (𝓝 (1 / 2)) := by
    have hlim := ((envelope_limit c k).sub (const_term C)).div_const (k : ℝ)
    have hval : ((k : ℝ) / 2 - 0) / k = 1 / 2 := by
      rw [div_eq_iff hk'.ne']
      ring
    rw [hval] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim
      (by simpa using envelope_limit B 1) ?_ hu
    filter_upwards [hl, hHF, hFV] with ε h₁ h₂ h₃
    rw [div_le_iff₀ hk']
    linarith
  have htop := (const_term C).add (hlimV.const_mul (k : ℝ))
  rw [zero_add, ← mul_div_assoc, mul_one] at htop
  exact ⟨hlimV,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (envelope_limit c k) htop hl
      ((hHF.and hFV).mono fun _ h => h.1.trans h.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (envelope_limit c k) htop
      ((hl.and hHF).mono fun _ h => h.1.trans h.2) hFV⟩

/-- For k = ⌊d/2⌋, equality and optimality of the coefficient on the right.
In the final clause b is any candidate replacing k for this single example. -/
theorem sharpness (V H F : Count fits) {k : ℕ} (hk : 0 < k)
    (hV : PowerUpper V.N 1) (hH : PowerLower H.N k)
    (hh : ∀ P, H.raw P ≤ F.raw P) (hC : 0 < C)
    (hfv : ∀ P, F.raw P ≤ C * V.raw P ^ k)
    {E : ℝ} (hVW : E = 2 * exponent F.N) :
    exponent V.N = 1 / 2 ∧ exponent H.N = (k : ℝ) / 2 ∧
    exponent F.N = (k : ℝ) / 2 ∧ E = (k : ℝ) ∧
    E = 2 * (k : ℝ) * min (exponent V.N) (exponent H.N) ∧
    ∀ b : ℝ, E ≤ 2 * b * min (exponent V.N) (exponent H.N) → (k : ℝ) ≤ b := by
  obtain ⟨v, a, f'⟩ := sharp_limits V H F hk hV hH hh hC hfv
  have hv : exponent V.N = 1 / 2 := v.liminf_eq
  have ha : exponent H.N = (k : ℝ) / 2 := a.liminf_eq
  have hf : exponent F.N = (k : ℝ) / 2 := f'.liminf_eq
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hmin : min (exponent V.N) (exponent H.N) = 1 / 2 := by
    rw [hv, ha, min_eq_left (by linarith)]
  refine ⟨hv, ha, hf, by linarith, ?_, ?_⟩
  · rw [hmin]
    linarith
  · rw [hmin]
    intro b hb
    linarith

/-- Four-dimensional counterexample conditional on two estimates for the
body, the finite combinatorial facts and the entropy–flag formula. -/
theorem four_counterexample (V H T F : Count fits)
    (hV : PowerUpper V.N 1) (hH : PowerLower H.N 2)
    (hh : ∀ P, H.raw P ≤ F.raw P) (hC : 0 < C)
    (hfv : ∀ P, F.raw P ≤ C * V.raw P ^ 2)
    (hFT : ∀ P, F.raw P ≤ 24 * T.raw P)
    (hTF : ∀ P, T.raw P ≤ 5 * F.raw P)
    {E : ℝ} (hVW : E = 2 * exponent F.N) :
    exponent V.N = 1 / 2 ∧ exponent H.N = 1 ∧ exponent T.N = 1 ∧
    exponent F.N = 1 ∧ E = 2 ∧ 2 * exponent V.N < E := by
  obtain ⟨hv, ha, hf, he, _⟩ := sharpness V H F (by decide : 0 < 2) hV hH hh hC hfv hVW
  rw [four_dimensional F T hFT hTF, hv, ha, hf, he]
  norm_num

/-- Passage from a finite separated grid to a power lower bound. For the
half-space estimate in Grid.lean, use A = 24 k². -/
theorem grid_to_power {N : ℝ → ℝ} {k : ℕ} {A : ℝ} (hA : 0 < A)
    (h : ∀ᶠ ε in small, ∀ m : ℕ, A * ε * (m : ℝ)^2 < 1 → (m : ℝ)^k ≤ N ε) :
    PowerLower N k := by
  refine ⟨(1 / (8 * A))^k, by positivity, ?_⟩
  have he : ∀ᶠ ε in small, 0 < ε := self_mem_nhdsWithin
  have he' : ∀ᶠ ε in small, ε < 1 / (2 * A) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  filter_upwards [h, he, he'] with ε hh hp hs
  let x := Real.sqrt (1 / (2 * A * ε))
  let m := ⌊x⌋₊
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 1 / (2 * A * ε) := Real.sq_sqrt (by positivity)
  have hx1 : 1 ≤ x := by
    have hge : 1 ≤ 1 / (2 * A * ε) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [(lt_div_iff₀ (by positivity : 0 < 2 * A)).mp hs]
    nlinarith
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hx1)
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmlo : (m : ℝ) ≤ x := Nat.floor_le hx
  have hmhi : x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hgrid : A * ε * (m : ℝ)^2 < 1 := by
    calc
      _ ≤ A * ε * x^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hmlo 2) (by positivity)
      _ = 1 / 2 := by rw [hx2]; field_simp
      _ < 1 := by norm_num
  have hl : 1 / (8 * A) * ε⁻¹ ≤ (m : ℝ)^2 := by
    calc
      _ = x^2 / 4 := by rw [hx2]; field_simp; norm_num
      _ ≤ (m : ℝ)^2 := by nlinarith
  rw [← mul_pow]
  calc
    _ ≤ ((m : ℝ)^2)^k := pow_le_pow_left₀ (by positivity) hl _
    _ = ((m : ℝ)^k)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (N ε)^2 := pow_le_pow_left₀ (by positivity) (hh m hgrid) 2

/-- If polygons with m vertices per disk give at most B m vertices and
error at most A/m² for all m ≥ m₀, rounding up gives a squared upper bound. -/
theorem polygon_to_power {N : ℝ → ℝ} {A B : ℝ} {m₀ : ℕ} (hA : 0 < A)
    (hB : 0 < B) (hn : ∀ᶠ ε in small, 1 ≤ N ε)
    (h : ∀ᶠ ε in small, ∀ m : ℕ, m₀ ≤ m → A ≤ ε * (m : ℝ)^2 → N ε ≤ B * m) :
    PowerUpper N 1 := by
  refine ⟨4 * B^2 * A, by positivity, ?_⟩
  have he : ∀ᶠ ε in small, 0 < ε := self_mem_nhdsWithin
  have he' : ∀ᶠ ε in small, ε < A / ((m₀ : ℝ) + 1)^2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  filter_upwards [h, he, he', hn] with ε hh hp hs hpos
  let x := Real.sqrt (A / ε)
  let m := ⌈x⌉₊
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = A / ε := Real.sq_sqrt (by positivity)
  have hx1 : (m₀ : ℝ) + 1 ≤ x := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hp, mul_comm]
    exact ((lt_div_iff₀ (by positivity)).mp hs).le
  have hmlo : x ≤ (m : ℝ) := Nat.le_ceil _
  have hmhi : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hm₀ : m₀ ≤ m := by exact_mod_cast (show (m₀ : ℝ) ≤ m by linarith)
  have heps : A ≤ ε * (m : ℝ)^2 := by
    rw [mul_comm, ← div_le_iff₀ hp, ← hx2]
    exact pow_le_pow_left₀ hx hmlo _
  have hcount := hh m hm₀ heps
  have hmx : (m : ℝ) ≤ 2 * x := by linarith [Nat.cast_nonneg (α := ℝ) m₀]
  calc
    _ ≤ (B * (2 * x)) ^ 2 := pow_le_pow_left₀ (by linarith)
      (hcount.trans (mul_le_mul_of_nonneg_left hmx hB.le)) _
    _ = 4 * B^2 * x^2 := by ring
    _ = _ := by rw [hx2, div_eq_mul_inv, pow_one]; ring

/-- The incidence calculation for the 4-dimensional bound. For each vertex
i, v i, e i, r i count the vertices, edges and faces of its 3-dimensional
vertex figure. E edges in the original polytope give 2E incidences. -/
theorem vertex_figure_bound {ι : Type*} [Fintype ι] (v e r : ι → ℝ)
    {E F T : ℝ} (euler : ∀ i, v i - e i + r i = 2)
    (inc : ∀ i, 3 * r i ≤ 2 * e i)
    (handshake : ∑ i, v i = 2 * E) (flags : F = ∑ i, 4 * e i)
    (edges : E ≤ T) : F ≤ 24 * T := by
  calc
    F = ∑ i, 4 * e i := flags
    _ ≤ ∑ i, 12 * v i :=
      Finset.sum_le_sum fun i _ => by linarith [euler i, inc i]
    _ = 12 * (2 * E) := by rw [← Finset.mul_sum, handshake]
    _ ≤ _ := by linarith

end HilbertAudit.Exponents
