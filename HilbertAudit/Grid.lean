import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
A discrete lower bound for the free sum of k disks.
Coordinates are literal pairs of reals.  We use the squared Euclidean
error in 2k dimensions, NOT the product / supremum norm on functions.
The finite grid avoids surface measure and wrap-around angle intervals.
-/
noncomputable section
namespace HilbertAudit.Grid

abbrev Pt := ℝ × ℝ
abbrev Blocks (k : ℕ) := Fin k → Pt

def len (x : Pt) := Real.sqrt (x.1^2 + x.2^2)
def ip (x y : Pt) := x.1 * y.1 + x.2 * y.2
variable {k m : ℕ} {ε δ : ℝ}

def K (k : ℕ) : Set (Blocks k) := {z | ∑ i, len (z i) ≤ 1}

def errSq (x y : Blocks k) := ∑ i, (len (x i - y i))^2

/-- Mutual pointwise distance at most ε, with attainment (compact sets). -/
structure Close (P : Set (Blocks k)) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  out : ∀ x ∈ P, ∃ y ∈ K k, errSq x y ≤ ε^2
  inn : ∀ y ∈ K k, ∃ x ∈ P, errSq x y ≤ ε^2

/-- Half-spaces with RHS 1. Every facet of a full-dimensional polytope
containing zero in its interior admits this normalization. -/
def cuts {ι : Type} (A : ι → Blocks k) : Set (Blocks k) :=
  {x | ∀ i, ∑ j, ip (A i j) (x j) ≤ 1}

lemma len_nn (x : Pt) : 0 ≤ len x := Real.sqrt_nonneg _
lemma len_sq (x : Pt) : len x ^ 2 = x.1^2 + x.2^2 :=
  Real.sq_sqrt (by positivity)
@[simp] lemma len_zero : len 0 = 0 := by simp [len]

lemma cauchy (x y : Pt) : ip x y ≤ len x * len y := by
  have h : ip x y ^ 2 ≤ (len x * len y)^2 := by
    rw [mul_pow, len_sq, len_sq]
    unfold ip
    nlinarith only [sq_nonneg (x.1*y.2 - x.2*y.1)]
  exact (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq
    (abs_of_nonneg (mul_nonneg (len_nn x) (len_nn y))))

lemma perturb (a x y : Pt) : ip a y ≤ ip a x + len a * len (x - y) := by
  have h := cauchy (x-y) (-a)
  have he : len (-a) = len a := by simp [len]
  rw [he] at h
  simp only [ip, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at *
  linarith

lemma blockDiff {x y : Blocks k} (h : errSq x y ≤ ε^2) (he : 0 ≤ ε) (i : Fin k) :
    len (x i - y i) ≤ ε := by
  have hb : len (x i - y i)^2 ≤ errSq x y :=
    Finset.single_le_sum (f := fun j => len (x j - y j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [hb.trans h, he, len_nn (x i-y i)]

lemma len_perturb {x y : Pt} (h : len (x-y) ≤ ε) (he : 0 ≤ ε) :
    len x ≤ len y + ε := by
  have hc := cauchy (x-y) y
  have h1 := len_sq (x-y)
  have h2 := len_sq x
  have h3 := len_sq y
  have h4 := mul_le_mul_of_nonneg_right h (len_nn y)
  have h5 : len (x-y)^2 ≤ ε^2 := by nlinarith [len_nn (x-y)]
  simp only [ip, Prod.fst_sub, Prod.snd_sub] at hc h1
  have hs : len x ^ 2 ≤ (len y + ε)^2 := by
    nlinarith only [hc,h1,h2,h3,h4,h5]
  exact (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_nonneg
    (add_nonneg (len_nn y) he)))

lemma outer {P : Set (Blocks k)} (h : Close P ε) (x : Blocks k) (hx : x ∈ P) :
    ∑ i, len (x i) ≤ 1 + (k : ℝ) * ε := by
  obtain ⟨y,hy,hd⟩ := h.out x hx
  change ∑ i, len (y i) ≤ 1 at hy
  calc
    _ ≤ ∑ i, (len (y i) + ε) := Finset.sum_le_sum fun i _ =>
       len_perturb (blockDiff hd h.nonneg i) h.nonneg
    _ ≤ _ := by simpa [Finset.sum_add_distrib] using
      (add_le_add_left hy ((k : ℝ) * ε))

def spike (j : Fin k) (u : Pt) : Blocks k := fun i => if i = j then u else 0

lemma spike_mem (j : Fin k) {u : Pt} (hu : len u = 1) : spike j u ∈ K k := by
  change ∑ i, len (spike j u i) ≤ 1
  simp [spike, apply_ite len, hu]

lemma ip_spike (a : Blocks k) (j : Fin k) (u : Pt) :
    ∑ i, ip (a i) (spike j u i) = ip (a j) u := by
  rw [Finset.sum_eq_single j]
  · simp [spike]
  · intro l _ hlj
    simp [spike, hlj, ip]
  · simp

lemma aligned {x : Pt} (hp : 0 < len x) : ∃ u : Pt, len u = 1 ∧ ip x u = len x := by
  refine ⟨(x.1 / len x, x.2 / len x), ?_, ?_⟩
  · have hs := len_sq (x.1 / len x, x.2 / len x)
    simp only [div_pow, ← add_div, ← len_sq, div_self (pow_ne_zero 2 hp.ne')] at hs
    nlinarith [len_nn (x.1 / len x, x.2 / len x)]
  · simp only [ip, ← mul_div_assoc, ← add_div]
    apply (div_eq_iff hp.ne').2
    nlinarith [len_sq x]

lemma row_bound {ι : Type} (A : ι → Blocks k) (h : Close (cuts A) ε)
    (i : ι) (j : Fin k) (hd : (k:ℝ)*ε < 1) :
    (1 - (k : ℝ)*ε) * len (A i j) ≤ 1 := by
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ (fun l => len (A i l))
    ⟨j,Finset.mem_univ j⟩
  have hjs := hs j (Finset.mem_univ j)
  apply le_trans (mul_le_mul_of_nonneg_left hjs (sub_nonneg.mpr hd.le))
  by_cases hb : 0 < len (A i s)
  · obtain ⟨u,hu,hau⟩ := aligned hb
    obtain ⟨x,hx,hdx⟩ := h.inn (spike s u) (spike_mem s hu)
    have z : ∑ l, ip (A i l) (spike s u l) ≤
        ∑ l, (ip (A i l) (x l) + len (A i s) * ε) := by
      refine Finset.sum_le_sum fun l hl => ?_
      exact (perturb _ _ _).trans (add_le_add le_rfl
        (mul_le_mul (hs l hl) (blockDiff hdx h.nonneg l) (len_nn _) (len_nn _)))
    rw [ip_spike, hau, Finset.sum_add_distrib] at z
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at z
    linarith only [z, hx i]
  · have hz := le_antisymm (le_of_not_gt hb) (len_nn _)
    simp [hz]

def sample (i : Fin m) : Pt :=
  ((i.val:ℝ)/m, Real.sqrt (1-((i.val:ℝ)/m)^2))

lemma sample_unit (i : Fin m) : len (sample i) = 1 := by
  have h : (i.val:ℝ) < (m:ℝ) := by exact_mod_cast i.isLt
  have hpos : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) h
  have hlo : 0 ≤ (i.val:ℝ)/m := by positivity
  have hhi := (div_lt_one hpos).mpr h
  have hc : 0 ≤ 1 - ((i.val:ℝ)/m)^2 := by nlinarith
  simp [len, sample, Real.sq_sqrt hc]

lemma separate {i j : Fin m} (hne : i ≠ j) :
    1 ≤ ((m:ℝ) * ((sample i).1 - (sample j).1))^2 := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hn : (m:ℝ) ≠ 0 := by positivity
  simp only [sample, mul_sub, mul_div_cancel₀ _ hn]
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with h|h
  · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    nlinarith
  · have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    nlinarith

lemma identify {i j : Fin m} {t a : ℝ} (ht : 4*t*(m:ℝ)^2 < 1)
    (hi : ((sample i).1-a)^2 ≤ t) (hj : ((sample j).1-a)^2 ≤ t) : i=j := by
  by_contra hne
  have h1 : ((sample i).1-(sample j).1)^2 ≤ 4*t := by
    nlinarith only [hi,hj,sq_nonneg ((sample i).1 + (sample j).1 - 2*a)]
  have h2 := separate hne
  rw [mul_pow] at h2
  linarith only [h2,ht,mul_le_mul_of_nonneg_right h1 (sq_nonneg (m:ℝ))]

lemma scaled_len (z : Pt) {t : ℝ} (ht : 0 ≤ t) :
    len (t • z) = t * len z := by
  have ha := len_sq (t • z)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ha
  rw [mul_pow, mul_pow, ← mul_add, ← len_sq, ← mul_pow] at ha
  exact (sq_eq_sq₀ (len_nn _) (mul_nonneg ht (len_nn _))).mp ha

lemma scaled_ip (a z : Pt) (t : ℝ) : ip a (t • z) = t * ip a z := by
  simp only [ip, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma cap {a u : Pt} (ha : len a ≤ 1) (hu : len u = 1) :
    (u.1-a.1)^2 ≤ 2*(1-ip a u) := by
  have hA : len a ^ 2 ≤ 1 := by nlinarith [len_nn a]
  rw [len_sq] at hA
  have hU := len_sq u
  rw [hu] at hU
  unfold ip
  nlinarith only [hA,hU,sq_nonneg (u.2-a.2)]

/-- Every tuple of grid directions forces a nearly aligned normal. -/
lemma cover {ι : Type} (A : ι → Blocks k) (h : Close (cuts A) ε)
    (hk : 0 < k) (he : 0 < ε) (hd : (k:ℝ)*ε < 1) (u : Blocks k)
    (hu : ∀ j, len (u j) = 1) :
    ∃ i, ∀ j, ((u j).1 - ((1-(k:ℝ)*ε) • (A i j)).1)^2 ≤ 6*(k:ℝ)*((k:ℝ)*ε) := by
  let d := (k:ℝ)*ε
  have hp : 0 < d := by unfold d; positivity
  have hk' : 0 < (k:ℝ) := by positivity
  let r := (1 + 2*d) / (k:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have heq : (k:ℝ) * r = 1 + 2*d := mul_div_cancel₀ _ hk'.ne'
  let z : Blocks k := fun j => r • u j
  have hz : z ∉ cuts A := by
    intro hz
    have hz' := outer h z hz
    have hv : ∀ j, len (z j) = r := by
      intro j
      simp [z,scaled_len _ hr.le,hu]
    simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul,heq] at hz'
    change 1+2*d ≤ 1+d at hz'
    linarith
  change ¬ ∀ i, ∑ j, ip (A i j) (z j) ≤ 1 at hz
  obtain ⟨i, hi⟩ := not_forall.mp hz
  have hv := lt_of_not_ge hi
  simp only [z, scaled_ip, ← Finset.mul_sum] at hv
  let c := fun j => (1-d) • A i j
  have hd' : 0 < 1-d := sub_pos.mpr hd
  have hc : ∀ j, len (c j) ≤ 1 := fun j => by
    rw [show c j = (1-d) • A i j from rfl, scaled_len _ hd'.le]
    exact row_bound A h i j hd
  have hnn : ∀ j, 0 ≤ 1-ip (c j) (u j) := by
    intro j
    apply sub_nonneg.mpr
    exact (cauchy _ _).trans (by rw [hu, mul_one]; exact hc j)
  have hsum : ∑ j, ip (c j) (u j) = (1-d)*∑ j, ip (A i j) (u j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [c,ip,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hv' : (k:ℝ) < (1+2*d)*∑ j, ip (A i j) (u j) := by
    have hhv := mul_lt_mul_of_pos_left hv hk'
    rw [mul_one,← mul_assoc,heq] at hhv
    exact hhv
  have htot : ∑ j, (1-ip (c j) (u j)) ≤ 3*(k:ℝ)*d := by
    rw [Finset.sum_sub_distrib,hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,mul_one]
    apply le_of_mul_le_mul_left _ (show 0 < 1+2*d by positivity)
    linarith only [mul_lt_mul_of_pos_left hv' hd',
      show 0 ≤ (k:ℝ)*d^2 by positivity]
  refine ⟨i, fun j => ?_⟩
  have hone : 1-ip (c j) (u j) ≤ 3*(k:ℝ)*d :=
    (Finset.single_le_sum (f := fun l => 1-ip (c l) (u l))
      (fun l _ => hnn l) (Finset.mem_univ j)).trans htot
  change ((u j).1-(c j).1)^2 ≤ 6*(k:ℝ)*d
  linarith only [hone,cap (hc j) (hu j)]

/-- Arbitrary normalized half-space descriptions of sufficiently accurate
approximations need at least m^k inequalities. -/
theorem halfspace_lower {ι : Type} [Fintype ι] (A : ι → Blocks k)
    (h : Close (cuts A) ε) (hk : 0 < k) (he : 0 < ε)
    (hd : (k:ℝ)*ε < 1) (hm : 24*(k:ℝ)^2*ε*(m:ℝ)^2 < 1) :
    m^k ≤ Fintype.card ι := by
  have hall := fun f : Fin k → Fin m =>
    cover A h hk he hd (fun j => sample (f j)) (fun j => sample_unit _)
  choose idx hidx using hall
  have hin : Function.Injective idx := by
    intro f g heq
    funext j
    have hf := hidx f j
    rw [heq] at hf
    exact identify (by linarith only [hm]) hf (hidx g j)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective idx hin

lemma point_bound {P : Set (Blocks k)} (h : Close P ε)
    {x : Blocks k} (hx : x ∈ P) (j : Fin k) : len (x j) ≤ 1+ε := by
  obtain ⟨y,hy,hd⟩ := h.out x hx
  exact (len_perturb (blockDiff hd h.nonneg j) h.nonneg).trans
    (add_le_add (le_trans (Finset.single_le_sum (f := fun i => len (y i))
      (fun i _ => len_nn _) (Finset.mem_univ j)) hy) le_rfl)

lemma no_reuse {P : Set (Blocks k)} (h : Close P ε)
    (hs : ε < 1/4) {x : Blocks k} (hx : x ∈ P)
    {j l : Fin k} (hj : 1-ε ≤ len (x j)) (hl : 1-ε ≤ len (x l)) : j = l := by
  by_contra hjl
  obtain ⟨y,hy,hd⟩ := h.out x hx
  have hpair : len (y j) + len (y l) ≤ 1 := by
    have sub := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({j,l} : Finset (Fin k))) (t := Finset.univ) (f := fun i => len (y i))
      (Finset.subset_univ _) (fun i _ _ => len_nn _)
    simpa [hjl] using (sub.trans hy)
  linarith only [hpair, hj, hl, hs, len_perturb (blockDiff hd h.nonneg j) h.nonneg,
    len_perturb (blockDiff hd h.nonneg l) h.nonneg]

lemma support_vertex {ι : Type} (v : ι → Blocks k)
    (h : Close (convexHull ℝ (Set.range v)) ε) (j : Fin k) {u : Pt} (hu : len u = 1) :
    ∃ i, 1-ε ≤ ip u (v i j) := by
  obtain ⟨x,hx,hd⟩ := h.inn (spike j u) (spike_mem j hu)
  have hi := perturb u (x j) (spike j u j)
  have hd' := blockDiff hd h.nonneg j
  have huu : ip u u = 1 := by
    unfold ip
    nlinarith [len_sq u]
  simp only [spike,if_true,huu,hu,one_mul] at hi hd'
  by_contra! hlt
  let S : Set (Blocks k) := {z | ip u (z j) < 1-ε}
  have hsub : Set.range v ⊆ S := by
    rintro _ ⟨i,rfl⟩
    exact hlt i
  have hconv : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    change ip u (y j) < 1-ε at hy
    change ip u (z j) < 1-ε at hz
    change ip u ((a • y + b • z) j) < 1-ε
    have he : ip u ((a • y + b • z) j) = a * ip u (y j) + b * ip u (z j) := by
      simp only [ip,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.snd_add,
        Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [he]
    have hm := mul_lt_mul_of_pos_left (max_lt hy hz) (show 0 < a+b by linarith)
    have hma := mul_le_mul_of_nonneg_left (le_max_left (ip u (y j)) (ip u (z j))) ha
    have hmb := mul_le_mul_of_nonneg_left (le_max_right (ip u (y j)) (ip u (z j))) hb
    rw [hab,one_mul] at hm
    linarith [congrArg (fun t => t*max (ip u (y j)) (ip u (z j))) hab]
  have hlt' : ip u (x j) < 1-ε := convexHull_min hsub hconv hx
  linarith

/-- A lower bound for a finite generating set under mutual Euclidean error.
We count each block separately, using the disjointness lemma above. -/
theorem vertex_lower {ι : Type} [Fintype ι] (v : ι → Blocks k)
    (h : Close (convexHull ℝ (Set.range v)) ε) (hs : ε < 1/4)
    (hm : 20*ε*(m:ℝ)^2 < 1) : k*m ≤ Fintype.card ι := by
  have hall := fun p : Fin k × Fin m => support_vertex v h p.1 (sample_unit p.2)
  choose idx hidx using hall
  have mem (i : ι) : v i ∈ convexHull ℝ (Set.range v) :=
    subset_convexHull ℝ (Set.range v) ⟨i,rfl⟩
  have hlarge (p : Fin k × Fin m) : 1-ε ≤ len (v (idx p) p.1) :=
    (hidx p).trans ((cauchy _ _).trans_eq (by rw [sample_unit,one_mul]))
  have hnear (p : Fin k × Fin m) :
      ((sample p.2).1 - (v (idx p) p.1).1)^2 ≤ 5*ε := by
    have h1 := len_sq (sample p.2)
    rw [sample_unit] at h1
    have h2 : len (v (idx p) p.1)^2 ≤ (1+ε)^2 := by
      have hn := len_nn (v (idx p) p.1)
      nlinarith [point_bound h (mem (idx p)) p.1]
    rw [len_sq] at h2
    have ht := hidx p
    unfold ip at ht
    have h3 : ε^2 ≤ ε := by nlinarith [h.nonneg]
    nlinarith only [h1,h2,ht,h3,sq_nonneg ((sample p.2).2 - (v (idx p) p.1).2)]
  have hin : Function.Injective idx := by
    intro p q heq
    have hp := hlarge p
    rw [heq] at hp
    have hblock := no_reuse h hs (mem (idx q)) hp (hlarge q)
    have hgrid := hnear p
    rw [heq,hblock] at hgrid
    exact Prod.ext hblock (identify (by linarith only [hm]) hgrid (hnear q))
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective idx hin

end HilbertAudit.Grid
