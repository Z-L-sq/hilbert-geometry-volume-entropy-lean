import HilbertAudit.Combined

open Filter Topology HilbertAudit.Exponents HilbertAudit.Grid HilbertAudit.Combined
noncomputable section
namespace HilbertAudit.Concrete

/-!
Minimize over *all* finite lists of generators and of normalized inequalities.
A list may contain redundant entries. The two lists are optimized separately.
Theorems below do not require an abstract polytope type, flag estimates,
or an entropy formula. Identifying the two minima with the standard face
counts of polytopes is a separate geometric step.
-/

def generatorSizes (k : ℕ) (ε : ℝ) : Set ℕ :=
  {n | ∃ (ι : Type) (_ : Fintype ι) (v : ι → Blocks k),
    Fintype.card ι = n ∧ Close (convexHull ℝ (Set.range v)) ε}

def cutSizes (k : ℕ) (ε : ℝ) : Set ℕ :=
  {n | ∃ (ι : Type) (_ : Fintype ι) (A : ι → Blocks k),
    Fintype.card ι = n ∧ Close (cuts A) ε}

def vertices (k : ℕ) (ε : ℝ) : ℝ := ↑(sInf (generatorSizes k ε))

def facets (k : ℕ) (ε : ℝ) : ℝ := ↑(sInf (cutSizes k ε))

def CutUpper (k : ℕ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ (ι : Type) (_ : Fintype ι) (A : ι → Blocks k),
    Fintype.card ι ≤ (4*m)^k ∧ Close (cuts A) (8/(m:ℝ)^2)

/-- Rounding up sqrt(8/ε) supplies an approximation for every small ε. -/
theorem choose_resolution :
    ∀ᶠ ε in small, ∃ m : ℕ, 3 ≤ m ∧ 8 / (m : ℝ)^2 ≤ ε ∧
      (m : ℝ)^2 ≤ 32 * ε⁻¹ := by
  have he : ∀ᶠ ε in small, 0 < ε := self_mem_nhdsWithin
  have he' : ∀ᶠ ε in small, ε < 1 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [he, he'] with ε hp hs
  let x := Real.sqrt (8 / ε)
  let m := ⌈x⌉₊
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = 8 / ε := Real.sq_sqrt (by positivity)
  have hx1 : 3 ≤ x := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hp]
    linarith
  have hmlo : x ≤ (m : ℝ) := Nat.le_ceil _
  have hmhi : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hm : 3 ≤ m := by exact_mod_cast hx1.trans hmlo
  refine ⟨m, hm, ?_, ?_⟩
  · have hm0 : 0 < m := by omega
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hp, ← hx2]
    exact pow_le_pow_left₀ hx hmlo _
  · calc
      _ ≤ (2 * x)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by rw [mul_pow, hx2, div_eq_mul_inv]; ring

/-- The existence of good explicit examples also proves that each natural
minimum is attained. In particular the empty-set default of sInf is unused
in a punctured right neighborhood of zero. -/
theorem upper_and_attained (S : ℝ → Set ℕ) (j : ℕ) {D : ℝ} (hD : 0 < D)
    (h : ∀ (ε : ℝ) (m : ℕ), 3 ≤ m → 8 / (m : ℝ)^2 ≤ ε →
      ∃ n ∈ S ε, (n : ℝ) ≤ (D * m)^j) :
    (∀ᶠ ε in small, sInf (S ε) ∈ S ε) ∧
    PowerUpper (fun ε => ↑(sInf (S ε))) j := by
  have hp : ∀ᶠ ε in small, 0 < ε := self_mem_nhdsWithin
  constructor
  · filter_upwards [choose_resolution] with ε he
    obtain ⟨m, hm, ha, _⟩ := he
    obtain ⟨n, hn, _⟩ := h ε m hm ha
    exact Nat.sInf_mem ⟨n, hn⟩
  · refine ⟨(D^2 * 32)^j, by positivity, ?_⟩
    filter_upwards [choose_resolution, hp] with ε he hpos
    obtain ⟨m, hm, ha, hb⟩ := he
    obtain ⟨n, hn, hsize⟩ := h ε m hm ha
    have hle : (↑(sInf (S ε)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sInf_le hn
    calc
      _ ≤ ((D * m)^j)^2 := pow_le_pow_left₀ (by positivity) (hle.trans hsize) _
      _ = (D^2 * (m : ℝ)^2)^j := by rw [← mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (D^2 * (32 * ε⁻¹))^j := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hb (sq_nonneg D)) _
      _ = _ := by rw [← mul_assoc, mul_pow (D^2 * 32)]

theorem lower_and_pos (N : ℝ → ℝ) (j : ℕ) {A : ℝ} (hA : 0 < A)
    (h : ∀ᶠ ε in small, ∀ m : ℕ, A * ε * (m : ℝ)^2 < 1 → (m : ℝ)^j ≤ N ε) :
    PowerLower N j ∧ (∀ᶠ ε in small, 1 ≤ N ε) := by
  refine ⟨grid_to_power hA h, ?_⟩
  have he : ∀ᶠ ε in small, ε < 1 / A :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  filter_upwards [h, he] with ε hh hp
  have hlt : A * ε < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hA).mp hp
  simpa using hh 1 (by simpa using hlt)

theorem vertex_limit (k : ℕ) (hk : 0 < k) (hu : VertexUpper k) :
    Tendsto (score (vertices k)) small (𝓝 (1 / 2)) := by
  have hex : ∀ (ε : ℝ) (m : ℕ), 3 ≤ m → 8 / (m : ℝ)^2 ≤ ε →
      ∃ n ∈ generatorSizes k ε, (n : ℝ) ≤ (((4 : ℝ)*k + 1) * m)^1 := by
    intro ε m hm he
    obtain ⟨ι, inst, v, hcard, hclose⟩ := hu m (by omega)
    refine ⟨Fintype.card ι, ⟨ι, inst, v, rfl, close_mono hclose he⟩, ?_⟩
    rw [pow_one]
    exact_mod_cast hcard
  obtain ⟨hatt, hupp⟩ := upper_and_attained (generatorSizes k) 1
    (D := (4 : ℝ)*k + 1) (by positivity) hex
  have he : ∀ᶠ ε in small, ε < 1 / 4 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  have hgrid : ∀ᶠ ε in small, ∀ m : ℕ,
      20 * ε * (m : ℝ)^2 < 1 → (m : ℝ)^1 ≤ vertices k ε := by
    filter_upwards [hatt, he] with ε ha hs
    intro m hm
    obtain ⟨ι, inst, v, heq, hclose⟩ := ha
    have hcard := (Nat.le_mul_of_pos_left m hk).trans (vertex_lower v hclose hs hm)
    unfold vertices
    rw [← heq, pow_one]
    exact_mod_cast hcard
  obtain ⟨hl, hp⟩ := lower_and_pos (vertices k) 1 (by norm_num : (0 : ℝ) < 20) hgrid
  simpa using power_limit hp hl hupp

theorem facet_limit (k : ℕ) (hk : 0 < k) (hc : CutUpper k) :
    Tendsto (score (facets k)) small (𝓝 ((k : ℝ) / 2)) := by
  have hex : ∀ (ε : ℝ) (m : ℕ), 3 ≤ m → 8 / (m : ℝ)^2 ≤ ε →
      ∃ n ∈ cutSizes k ε, (n : ℝ) ≤ ((4 : ℝ) * m)^k := by
    intro ε m hm he
    obtain ⟨ι, inst, A, hcard, hclose⟩ := hc m hm
    refine ⟨Fintype.card ι, ⟨ι, inst, A, rfl, close_mono hclose he⟩, ?_⟩
    exact_mod_cast hcard
  obtain ⟨hatt, hupp⟩ := upper_and_attained (cutSizes k) k (D := 4) (by norm_num) hex
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : ∀ᶠ ε in small, 0 < ε := self_mem_nhdsWithin
  have he' : ∀ᶠ ε in small, ε < 1 / (k : ℝ) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  have hgrid : ∀ᶠ ε in small, ∀ m : ℕ,
      24 * (k : ℝ)^2 * ε * (m : ℝ)^2 < 1 → (m : ℝ)^k ≤ facets k ε := by
    filter_upwards [hatt, he, he'] with ε ha hp hs
    intro m hm
    obtain ⟨ι, inst, A, heq, hclose⟩ := ha
    have hd : (k : ℝ) * ε < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hk').mp hs
    have hcard := halfspace_lower A hclose hk hp hd hm
    unfold facets
    rw [← heq]
    exact_mod_cast hcard
  obtain ⟨hl, hp⟩ := lower_and_pos (facets k) k (A := 24 * (k : ℝ)^2)
    (by positivity) hgrid
  exact power_limit hp hl hupp

theorem concrete_limits (k : ℕ) (hk : 0 < k) (hu : VertexUpper k) (hc : CutUpper k) :
    Tendsto (score (vertices k)) small (𝓝 (1 / 2)) ∧
    Tendsto (score (facets k)) small (𝓝 ((k : ℝ) / 2)) :=
  ⟨vertex_limit k hk hu, facet_limit k hk hc⟩

theorem concrete_exponents (k : ℕ) (hk : 0 < k) (hu : VertexUpper k) (hc : CutUpper k) :
    exponent (vertices k) = 1 / 2 ∧ exponent (facets k) = (k : ℝ) / 2 :=
  ⟨(vertex_limit k hk hu).liminf_eq, (facet_limit k hk hc).liminf_eq⟩

theorem four_dimensional_gap (hu : VertexUpper 2) (hc : CutUpper 2) :
    exponent (vertices 2) = 1 / 2 ∧ exponent (facets 2) = 1 ∧
    exponent (vertices 2) < exponent (facets 2) := by
  obtain ⟨hv, hf⟩ := concrete_exponents 2 (by decide) hu hc
  rw [hv, hf]
  norm_num

end HilbertAudit.Concrete
