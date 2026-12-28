import HilbertAudit.Grid
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Option

noncomputable section
namespace HilbertAudit.Grid
open Real
variable {k m : ℕ} 
abbrev Net (m : ℕ) := Bool × Fin (m+1)
def circ (s : Bool) (t : ℝ) : Pt := (cos t, if s then sin t else -sin t)
def node (i : Net m) : Pt := circ i.1 (i.2.val * (π/(m:ℝ)))

lemma circ_unit (s : Bool) (t : ℝ) : len (circ s t) = 1 := by
  have he : len (circ s t) ^ 2 = 1 := by
    rw [len_sq]
    cases s <;> simp [circ,cos_sq_add_sin_sq]
  nlinarith [len_nn (circ s t)]

lemma parametrization {u : Pt} (h : len u = 1) :
    ∃ (s : Bool) (t : ℝ), 0 ≤ t ∧ t ≤ π ∧ u = circ s t := by
  have hxy := len_sq u
  rw [h] at hxy
  have hcos := cos_arccos (x:=u.1) (by nlinarith [sq_nonneg u.2])
    (by nlinarith [sq_nonneg u.2])
  have hsin : sin (arccos u.1) = |u.2| := by
    rw [sin_arccos, show 1-u.1^2 = u.2^2 by linarith, sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ u.2
  · exact ⟨true,_, arccos_nonneg u.1, arccos_le_pi _, by
      simp [circ,hcos,hsin,abs_of_nonneg hy]⟩
  · exact ⟨false,_, arccos_nonneg u.1, arccos_le_pi _, by
      simp [circ,hcos,hsin,abs_of_neg (lt_of_not_ge hy)]⟩

lemma cosine_loss (x : ℝ) : 1-x^2/2 ≤ cos x := by
  have hb : sin (x/2)^2 ≤ (x/2)^2 := sq_le_sq.mpr abs_sin_le_abs
  have hc := cos_two_mul' (x/2)
  rw [show 2*(x/2)=x by ring] at hc
  nlinarith only [hc,hb,sin_sq_add_cos_sq (x/2)]

lemma net_unit_support (hm : 2 ≤ m) {u : Pt} (h : len u = 1) :
    ∃ i : Net m, 1 - 8/(m:ℝ)^2 ≤ ip u (node i) := by
  obtain ⟨s,t,ht,hpi,rfl⟩ := parametrization h
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let q := π / (m:ℝ)
  have hq : 0 < q := by unfold q; positivity
  let i := ⌊t/q⌋₊
  have hlo : (i:ℝ) * q ≤ t := (le_div_iff₀ hq).mp (Nat.floor_le (by positivity))
  have hhi : t < ((i:ℝ)+1)*q := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)
  have hi : (i:ℝ) ≤ m := (mul_le_mul_iff_left₀ hq).mp (hlo.trans
    (by unfold q; rwa [mul_div_cancel₀ _ hm0.ne']))
  have his : i ≤ m := by exact_mod_cast hi
  refine ⟨(s,⟨i,by omega⟩),?_⟩
  change _ ≤ ip (circ s t) (circ s (↑i*q))
  have he : ip (circ s t) (circ s (↑i*q)) = cos (t-↑i*q) := by
    cases s <;> simp [ip,circ,cos_sub]
  rw [he]
  apply le_trans _ (cosine_loss _)
  have hx : (t-↑i*q)^2 ≤ (4/(m:ℝ))^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hlo) (le_trans (by linarith : t-↑i*q ≤ q)
      (div_le_div_of_nonneg_right pi_le_four hm0.le)) _
  rw [div_pow] at hx
  rw [div_eq_mul_inv] at hx
  rw [div_eq_mul_inv (8:ℝ)]
  linarith only [hx]

lemma net_support (hm : 2 ≤ m) (x : Pt) :
    ∃ i : Net m, (1 - 8/(m:ℝ)^2) * len x ≤ ip x (node i) := by
  by_cases hx : 0 < len x
  · obtain ⟨i,hi⟩ := net_unit_support hm (u:=(x.1/len x,x.2/len x)) (by
      have hs := len_sq (x.1 / len x, x.2 / len x)
      simp only [div_pow, ← add_div, ← len_sq, div_self (pow_ne_zero 2 hx.ne')] at hs
      nlinarith [len_nn (x.1 / len x, x.2 / len x)])
    simp only [ip,div_mul_eq_mul_div, ← add_div] at hi
    exact ⟨i, (le_div_iff₀ hx).mp hi⟩
  · have hz : len x = 0 := le_antisymm (not_lt.mp hx) (len_nn _)
    have hs := len_sq x
    rw [hz] at hs
    exact ⟨(true,⟨0,by omega⟩), by
      rw [hz]
      simp [ip,show x.1 = 0 by nlinarith [sq_nonneg x.2],
        show x.2 = 0 by nlinarith [sq_nonneg x.1]]⟩

lemma len_smul (a : ℝ) (u : Pt) : len (a • u) = |a| * len u := by
  have h : len (a • u) ^ 2 = (|a| * len u)^2 := by
    rw [len_sq, mul_pow, sq_abs,len_sq]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  exact (sq_eq_sq₀ (len_nn _) (mul_nonneg (abs_nonneg _) (len_nn _))).mp h

lemma convexK (k : ℕ) : Convex ℝ (K k) := by
  intro x hx y hy a b ha hb hab
  change ∑ i, len (x i) ≤ 1 at hx
  change ∑ i, len (y i) ≤ 1 at hy
  change ∑ i, len ((a • x + b • y) i) ≤ 1
  calc
    _ ≤ ∑ i, (a * len (x i) + b * len (y i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
      have h := len_perturb (x:= a • x i + b • y i) (y:=a • x i)
        (ε:=len (b • y i)) (by simp) (len_nn _)
      rwa [len_smul a,len_smul b,abs_of_nonneg ha,abs_of_nonneg hb] at h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,hab]

lemma sandwich {P : Set (Blocks k)} {ε d : ℝ} (he : 0 ≤ ε) (_hd : 0 ≤ d)
    (hu : d ≤ 1) (hl : 1-ε ≤ d) (ho : P ⊆ K k)
    (hi : ∀ y ∈ K k, d • y ∈ P) : Close P ε := by
  refine ⟨he, fun x hx => ⟨x,ho hx, by simp [errSq]; positivity⟩, ?_⟩
  intro y hy
  refine ⟨d • y,hi y hy,?_⟩
  change ∑ i, len (y i) ≤ 1 at hy
  apply le_trans (Finset.sum_sq_le_sq_sum_of_nonneg (f:=fun i => len ((d • y) i - y i))
    (s:=Finset.univ) (fun _ _ => len_nn _))
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => len_nn _) _ 2
  have hs (z : Pt) : d • z - z = (d-1) • z := by rw [sub_smul,one_smul]
  simp only [Pi.smul_apply, hs, len_smul, abs_of_nonpos (sub_nonpos.mpr hu)]
  rw [← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ -(d-1))]

abbrev VIdx (k m : ℕ) := Option (Fin k × Net m)
def gen : VIdx k m → Blocks k
  | none => 0
  | some (j,i) => spike j (node i)

lemma spike_eval (L : StrongDual ℝ (Blocks k)) (j : Fin k) (u : Pt) :
    L (spike j u) = ip (L (spike j (1,0)), L (spike j (0,1))) u := by
  have he : spike j u = u.1 • spike j (1,0) + u.2 • spike j (0,1) := by
    funext i
    by_cases h : i = j <;> simp [spike,h,Prod.smul_mk]
  rw [he,map_add,map_smul,map_smul]
  simp only [smul_eq_mul,ip]; ring

lemma v_inner (k m : ℕ) (hm : 2 ≤ m) (x : Blocks k) (hx : x ∈ K k) :
    (max 0 (1-8/(m:ℝ)^2)) • x ∈ convexHull ℝ (Set.range (gen : VIdx k m → Blocks k)) := by
  let v := (gen : VIdx k m → Blocks k)
  let d := max 0 (1-8/(m:ℝ)^2)
  have hd : 0 ≤ d := le_max_left _ _
  by_contra hn
  obtain ⟨L,b,hL,hb⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (Set.finite_range v).isCompact_convexHull.isClosed hn
  have hgen (i : VIdx k m) : L (v i) < b :=
    hL _ (subset_convexHull ℝ (Set.range v) ⟨i,rfl⟩)
  have hb0 : 0 < b := by simpa [v,gen] using hgen none
  have each (j : Fin k) : d * L (spike j (x j)) ≤ b * len (x j) := by
    let a := (L (spike j (1,0)), L (spike j (0,1)))
    obtain ⟨i,hi⟩ := net_support hm a
    have hh : L (spike j (node i)) < b := hgen (some (j,i))
    rw [spike_eval] at hh
    have haa : d * len a ≤ b := by
      unfold d
      rw [max_mul_of_nonneg _ _ (len_nn _), zero_mul]
      exact max_le hb0.le (hi.trans hh.le)
    rw [spike_eval]
    apply le_trans (mul_le_mul_of_nonneg_left (cauchy a (x j)) hd)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right haa (len_nn _)
  have decomp : (∑ j, spike j (x j)) = x := by
    funext i
    simp [Finset.sum_apply,spike]
  apply hb.not_ge
  change ∑ i, len (x i) ≤ 1 at hx
  change L (d • x) ≤ b
  rw [map_smul,smul_eq_mul,← decomp,map_sum,Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun i _ => each i)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right hb0.le hx

/-- A polygonal free sum using two semicircles with m subintervals each. -/
theorem vertex_upper (k m : ℕ) (hm : 2 ≤ m) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → Blocks k),
      Fintype.card ι ≤ (4*k+1)*m ∧ Close (convexHull ℝ (Set.range v)) (8/(m:ℝ)^2) := by
  refine ⟨VIdx k m,inferInstance,gen,?_,?_⟩
  · simp only [VIdx,Net,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    nlinarith
  · have he : 0 ≤ 8/(m:ℝ)^2 := by positivity
    apply sandwich he (le_max_left _ _) (max_le zero_le_one (sub_le_self _ he))
      (le_max_right _ _) _ (v_inner k m hm)
    refine convexHull_min ?_ (convexK k)
    rintro _ ⟨(_|⟨j,i⟩),rfl⟩
    · simp [gen,K]
    · exact spike_mem _ (circ_unit _ _)

abbrev AIdx (k m : ℕ) := Fin k → Net m
def row (d : ℝ) (i : AIdx k m) : Blocks k := fun j => d⁻¹ • node (i j)
lemma row_eval {d : ℝ} (hd : 0 < d) (i : AIdx k m) (x : Blocks k) :
    (∑ j, ip (row d i j) (x j)) ≤ 1 ↔ ∑ j, ip (x j) (node (i j)) ≤ d := by
  have eq (j : Fin k) : ip (row d i j) (x j) = d⁻¹ * ip (x j) (node (i j)) := by
    simp only [ip,row,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  simp only [eq, ← Finset.mul_sum, inv_mul_le_iff₀ hd,mul_one]

/-- Cartesian products of the nets give an explicit half-space approximation. -/
theorem cut_upper (k m : ℕ) (hm : 3 ≤ m) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Blocks k),
      Fintype.card ι ≤ (4*m)^k ∧ Close (cuts A) (8/(m:ℝ)^2) := by
  let d := 1-8/(m:ℝ)^2
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < d := sub_pos.mpr ((div_lt_iff₀ (by nlinarith : 0 < (m:ℝ)^2)).mpr
    (by nlinarith))
  refine ⟨AIdx k m,inferInstance,row d,?_,?_⟩
  · simp only [AIdx,Net,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_le_pow_left (by omega) _
  · have he : 0 ≤ 8/(m:ℝ)^2 := by positivity
    apply sandwich he hd.le (sub_le_self _ he) le_rfl
    · intro x hx
      choose i hi using fun j => net_support (show 2 ≤ m by omega) (x j)
      have hh := (row_eval hd i x).mp (hx i)
      change ∑ j, len (x j) ≤ 1
      apply (mul_le_mul_iff_right₀ hd).mp
      rw [mul_one, Finset.mul_sum]
      exact (Finset.sum_le_sum fun j _ => hi j).trans hh
    · intro x hx i
      apply (row_eval hd i _).mpr
      change ∑ j, len (x j) ≤ 1 at hx
      calc
        _ ≤ ∑ j, d * len (x j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply le_trans (cauchy _ _)
          rw [Pi.smul_apply,len_smul,abs_of_pos hd,show len (node (i j)) = 1 from
            circ_unit _ _,mul_one]
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hd.le hx

end HilbertAudit.Grid
