import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
set_option autoImplicit false

theorem mantel23 {V : Type} [Fintype V] (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : V → V → ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hS : ∀ i j, A i j = A j i) (hT : ∀ i j k, A i j * A j k * A k i = 0)
    (hm : ∑ i, w i ≤ 2 / 5) :
    ∑ i, w i * (∑ j, w j * A i j) ≤ 2 / 25 := by
  let d (i : V) := ∑ j, w j * A i j
  let E := ∑ i, w i * d i
  let Q := ∑ i, w i * d i ^ 2
  let T := ∑ i, w i
  let W (i j : V) := w i * w j * A i j
  have hW (i j : V) : 0 ≤ W i j := by
    rcases hA i j with h | h
    · simp [W, h]
    · simpa [W, h] using mul_nonneg (hw i) (hw j)
  have hWs (i j : V) : W i j = W j i := by
    dsimp [W]
    rw [hS i j, mul_comm (w i) (w j)]
  have hrow (i : V) : ∑ j, W i j = w i * d i := by
    simp only [d, W, Finset.mul_sum, mul_assoc]
  have hdegree (i j : V) (ha : A i j = 1) : d i + d j ≤ T := by
    dsimp [d,T]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have h := hT i j k
    rw [ha, hS k i, one_mul] at h
    rcases hA i k with hi | hi <;> rcases hA j k with hj | hj
    all_goals rw [hi,hj] at h ⊢
    all_goals nlinarith only [hw k,h]
  have hpair (i j : V) : W i j * (d i + d j) ≤ (2 / 5) * W i j := by
    rcases hA i j with hi | hi
    · simp [W,hi]
    · rw [mul_comm (2/5 : ℝ)]
      exact mul_le_mul_of_nonneg_left ((hdegree i j hi).trans hm) (hW i j)
  have hsum := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpair i j))
  have hleft : ∑ i, ∑ j, W i j * d i = Q := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, hrow]
    ring
  have hright : ∑ i, ∑ j, W i j * d j = Q := by
    rw [Finset.sum_comm]
    simpa only [hWs] using hleft
  have hQE : Q + Q ≤ (2 / 5) * E := by
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    rw [hleft, hright] at hsum
    simpa only [E, ← Finset.mul_sum, hrow] using hsum
  have hpoint (i : V) : 0 ≤ w i * d i ^ 2 - (2/5) * (w i * d i) + (1/25) * w i := by
    calc
      0 ≤ w i * (d i - 1/5) ^ 2 := mul_nonneg (hw i) (sq_nonneg _)
      _ = w i * d i ^ 2 - (2/5) * (w i * d i) + (1/25) * w i := by ring
  have htotal := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hpoint i)
  have hv : 0 ≤ Q - (2/5) * E + (1/25) * T := by
    simpa only [Q,E,T,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] using htotal
  change E ≤ _
  linarith only [hQE,hv, show T ≤ 2/5 from hm]

set_option autoImplicit false

theorem tangent23 (m r : ℝ) (hr : 0 ≤ r) (hm : m ≤ 3 / 10)
    (he : r ^ 2 = m) :
    2 * m ^ 2 - (19 / 10) * m * r ≤ 9 / 1280 - (37 / 80) * m := by
  have hcap : r ≤ 11 / 20 := by
    by_contra! h
    have hp := mul_pos (show 0 < r - 11 / 20 by linarith)
      (show 0 < r + 11 / 20 by linarith)
    nlinarith only [hp, he, hm]
  have hquad : 0 ≤ 9 + 72 * r - 160 * r ^ 2 := by
    have hpr := mul_nonneg hr (sub_nonneg.mpr hcap)
    nlinarith only [hcap, hpr]
  have hcert : 0 ≤ (4 * r - 1) ^ 2 * (9 + 72 * r - 160 * r ^ 2) / 1280 :=
    div_nonneg (mul_nonneg (sq_nonneg _) hquad) (by norm_num)
  rw [← he]
  calc
    2 * (r ^ 2) ^ 2 - (19 / 10) * r ^ 2 * r ≤
      2 * (r ^ 2) ^ 2 - (19 / 10) * r ^ 2 * r +
        ((4 * r - 1) ^ 2 * (9 + 72 * r - 160 * r ^ 2) / 1280) :=
          le_add_of_nonneg_right hcert
    _ = 9 / 1280 - (37 / 80) * r ^ 2 := by ring

theorem finish23 (E cost : ℝ) (hE : 1 / 25 ≤ E)
    (hcost : cost ≤ E + 9 / 1280 - (37 / 80) * (3 * E) +
      4 * (19 / 80 : ℝ) ^ 2 * (1 / 3 - 3 * E)) :
    cost ≤ 1 / 25 := by
  norm_num at hcost ⊢
  linarith

set_option autoImplicit false
namespace LocalBalance23
noncomputable section
variable {V : Type} [Fintype V]

/-- Oriented edge e u v means color(v) = color(u)+1 modulo three.
Every actual edge occurs once. The two opposite weighted degrees are equal. -/
structure Graph (V : Type) [Fintype V] where
  w : V → ℝ
  wn : ∀ v, 0 ≤ w v
  total : ∑ v, w v = 1
  color : V → ZMod 3
  e : V → V → ℝ
  bit : ∀ u v, e u v = 0 ∨ e u v = 1
  forward : ∀ u v, e u v = 1 → color v = color u + 1
  triangle : ∀ u v r, e u v * e v r * e r u = 0
  balance : ∀ v, ∑ u, w u * e u v = ∑ u, w u * e v u

namespace Graph
variable (G : Graph V)

def av (f : V → ℝ) := ∑ v, G.w v * f v
def m (x : V) := G.av (G.e x)
def edge := G.av G.m
def mom := G.av fun x => G.m x ^ 2
def a (x y : V) := G.e x y + G.e y x
def cost (χ : V → Bool) : ℝ :=
  G.av fun u => G.av fun v => if χ u = χ v then G.e u v else 0

lemma av_congr {f g : V → ℝ} (h : ∀ v, f v = g v) : G.av f = G.av g := congrArg _ (funext h)
lemma av_mono {f g : V → ℝ} (h : ∀ v, f v ≤ g v) : G.av f ≤ G.av g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (G.wn i)

lemma av_comm (f : V → V → ℝ) :
    (G.av fun i => G.av fun j => f i j) = G.av fun j => G.av fun i => f i j := by
  simp only [av, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun j => Fintype.sum_congr _ _ fun i => mul_left_comm _ _ _
@[simp] lemma av_const (c : ℝ) : (G.av fun _ => c) = c := by
  simp only [av, ← Finset.sum_mul, G.total, one_mul]
@[simp] lemma av_add (f g : V → ℝ) :
    (G.av fun v => f v + g v) = G.av f + G.av g := by
  simp only [av, mul_add, Finset.sum_add_distrib]
@[simp] lemma av_sub (f g : V → ℝ) :
    (G.av fun v => f v - g v) = G.av f - G.av g := by
  simp only [av, mul_sub, Finset.sum_sub_distrib]
@[simp] lemma av_mul (c : ℝ) (f : V → ℝ) :
    (G.av fun v => c * f v) = c * G.av f := by
  simp only [av, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun i => mul_left_comm _ _ _
@[simp] lemma av_mul' (f : V → ℝ) (c : ℝ) :
    (G.av fun v => f v * c) = G.av f * c := by
  simp only [av, Finset.sum_mul, mul_assoc]
lemma av_nonneg {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) : 0 ≤ G.av f := by
  simpa using G.av_mono (f := fun _ => 0) hf

lemma exists_av_le (f : V → ℝ) (b : ℝ) (h : G.av f ≤ b) : ∃ v, f v ≤ b := by
  by_contra! hv
  have hh : 0 < ∑ v, G.w v := by rw [G.total]; norm_num
  obtain ⟨u, hu, hwu⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => G.wn i)).mp hh
  have h' := Finset.sum_pos' (s := Finset.univ)
    (f := fun i => G.w i * (f i - b))
    (fun i _ => mul_nonneg (G.wn _) (sub_nonneg.mpr (hv i).le))
    ⟨u, hu, mul_pos hwu (sub_pos.mpr (hv u))⟩
  change 0 < G.av (fun i => f i - b) at h'
  simp only [av_sub, av_const] at h'
  linarith

lemma enn (x y : V) : 0 ≤ G.e x y := by rcases G.bit x y with h|h <;> simp [h]
lemma ele (x y : V) : G.e x y ≤ 1 := by rcases G.bit x y with h|h <;> simp [h]
lemma mnn (v : V) : 0 ≤ G.m v := G.av_nonneg (G.enn v)
lemma m_out (v : V) : (G.av fun u => G.e v u) = G.m v := rfl
lemma m_in (v : V) : (G.av fun u => G.e u v) = G.m v := G.balance v
lemma a_mass (v : V) : (G.av fun u => G.a v u) = 2 * G.m v := by
  simp only [a, av_add, m_in, m_out]; ring

lemma plus3 (x : ZMod 3) : x + 1 + 1 + 1 = x := by revert x; decide
lemma neq1 (x : ZMod 3) : x + 1 ≠ x := by revert x; decide
lemma neq2 (x : ZMod 3) : x + 1 + 1 ≠ x := by revert x; decide
lemma three (x y : ZMod 3) : y = x ∨ y = x + 1 ∨ y = x + 1 + 1 := by revert x y; decide
lemma ez {x y : V} (h : G.color y ≠ G.color x + 1) : G.e x y = 0 :=
  (G.bit x y).resolve_right (h ∘ G.forward x y)
lemma ez_same {x y : V} (h : G.color y = G.color x) : G.e x y = 0 := by
  apply G.ez
  rw [h]; exact (neq1 _).symm
lemma opposite {x y : V} (h : G.e x y = 1) : G.e y x = 0 := by
  apply G.ez; rw [G.forward x y h]; exact (neq2 _).symm
lemma abit (x y : V) : G.a x y = 0 ∨ G.a x y = 1 := by
  rcases G.bit x y with h|h
  · simpa [a,h] using G.bit y x
  · simp [a,h,G.opposite h]
lemma asymm (x y : V) : G.a x y = G.a y x := add_comm _ _
lemma ecorners {x y : V} (h : G.e x y = 1) (r : V) : G.a r x * G.a r y = 0 := by
  have hc := G.forward x y h
  rcases three (G.color x) (G.color r) with hr|hr|hr
  · simp [a, G.ez_same hr, G.ez_same hr.symm]
  · have hr' : G.color r = G.color y := hr.trans hc.symm
    simp [a,G.ez_same hr',G.ez_same hr'.symm]
  · have h1 : G.e x r = 0 := G.ez (by rw [hr]; exact neq1 _)
    have h2 : G.e r y = 0 := G.ez (by rw [hr,hc,plus3]; exact neq1 _)
    have hT := G.triangle r x y
    simpa [a,h1,h2,h] using hT
lemma atri (x y r : V) : G.a x y * G.a y r * G.a r x = 0 := by
  rcases G.bit x y with h|h
  · rcases G.bit y x with h'|h'
    · simp [a,h,h']
    · rw [G.asymm y r, mul_assoc, G.ecorners h' r, mul_zero]
  · rw [G.asymm y r, mul_assoc, mul_comm (G.a r y), G.ecorners h r, mul_zero]


/-- High-degree case, by weighted Mantel on the complement of one neighborhood. -/
lemma large (r : V) (hr : 3 / 10 ≤ G.m r) : ∃ χ, G.cost χ ≤ 1 / 25 := by
  let q (u : V) := 1 - G.a r u
  let χ (u : V) := decide (G.a r u = 1)
  let W (u : V) := G.w u * q u
  have hW (u : V) : 0 ≤ W u := by
    rcases G.abit r u with h|h <;> simp [W,q,h,G.wn]
  have hm : ∑ u, W u ≤ 2 / 5 := by
    change G.av (fun u => 1 - G.a r u) ≤ _
    rw [av_sub,av_const,a_mass]
    linarith
  have ht := mantel23 W hW G.a G.abit G.asymm G.atri hm
  let I := G.av fun u => G.av fun v => q u * (q v * G.e u v)
  have hp : G.cost χ = I := by
    apply G.av_congr; intro u
    apply G.av_congr; intro v
    rcases G.bit u v with h|h
    · simp [h]
    have hh := G.ecorners h r
    rcases G.abit r u with hu|hu <;> rcases G.abit r v with hv|hv <;>
      simp [χ,q,h,hu,hv] at hh ⊢
  have hi : (∑ u, W u * (∑ v, W v * G.a u v)) = I + I := by
    have hj : (G.av fun u => G.av fun v => q u * (q v * G.e v u)) = I := by
      rw [av_comm]
      apply G.av_congr; intro u
      apply G.av_congr; intro v
      ring
    have hk : (∑ u, W u * (∑ v, W v * G.a u v)) =
        G.av fun u => G.av fun v => q u * (q v * G.a u v) := by
      simp only [W,av,Finset.mul_sum,mul_assoc]
      exact Fintype.sum_congr _ _ fun u => Fintype.sum_congr _ _ fun v => by ring
    rw [hk]
    simp only [a,mul_add,av_add]
    rw [hj]
  rw [hi] at ht
  exact ⟨χ, by linarith⟩

def tag (t : ZMod 3) (x : V) : ℝ := if G.color x = t then 1 else 0
def pair (t : ZMod 3) := G.av fun u => G.tag t u * G.m u
def part (t : ZMod 3) := G.av (G.tag t)
lemma tsum (v : V) : G.tag 0 v + G.tag 1 v + G.tag 2 v = 1 := by
  unfold tag
  generalize G.color v = c
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 from (by revert c; decide)) with h|h|h <;> rw [h] <;> norm_num [show (0:ZMod 3) ≠ 2 by decide, show (1:ZMod 3) ≠ 2 by decide, show (2:ZMod 3) ≠ 0 by decide, show (2:ZMod 3) ≠ 1 by decide, show (2:ZMod 3)+1=0 by decide, show (3:ZMod 3)=0 by decide]
lemma part_sum : G.part 0 + G.part 1 + G.part 2 = 1 := by
  unfold part
  rw [← av_add, ← av_add]
  simp only [tsum,av_const]
lemma pair_next (i : ZMod 3) : G.pair i = G.pair (i+1) := by
  have h (u v : V) : G.tag i u * G.e u v = G.tag (i+1) v * G.e u v := by
    rcases G.bit u v with h|h
    · simp [h]
    simp [tag,G.forward u v h]
  calc
    G.pair i = G.av (fun u => G.av fun v => G.tag i u * G.e u v) := by
      simp only [pair,av_mul,m_out]
    _ = G.av (fun u => G.av fun v => G.tag (i+1) v * G.e u v) := by
      exact G.av_congr fun u => G.av_congr (h u)
    _ = G.pair (i+1) := by
      rw [av_comm]
      simp only [pair,av_mul,m_in]
lemma pair_val (i : ZMod 3) : G.pair i = G.edge / 3 := by
  have h01 : G.pair 0 = G.pair 1 := by simpa using G.pair_next 0
  have h12 : G.pair 1 = G.pair 2 := by
    rw [G.pair_next 1, show (1:ZMod 3)+1=2 by decide]
  have he : G.pair 0 + G.pair 1 + G.pair 2 = G.edge := by
    unfold pair edge
    rw [← av_add, ← av_add]
    apply G.av_congr
    intro u
    rw [← add_mul, ← add_mul, G.tsum, one_mul]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from (by revert i; decide)) with hh|hh|hh <;> rw [hh] <;> linarith

lemma low (he : G.edge/3 ≤ 1/25) : ∃ χ, G.cost χ ≤ 1/25 := by
  let χ (v : V) := decide (G.color v = 0)
  use χ
  apply le_trans _ he
  rw [← G.pair_val 1]
  have hp (u v : V) :
      (if χ u = χ v then G.e u v else 0) = G.tag 1 u * G.e u v := by
    rcases G.bit u v with h|h
    · simp [h]
    simp only [χ,tag,G.forward u v h,h]
    generalize G.color u = c
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 from (by revert c; decide)) with h|h|h <;> rw [h] <;> norm_num [show (0:ZMod 3) ≠ 2 by decide, show (1:ZMod 3) ≠ 2 by decide, show (2:ZMod 3) ≠ 0 by decide, show (2:ZMod 3) ≠ 1 by decide, show (2:ZMod 3)+1=0 by decide, show (3:ZMod 3)=0 by decide]
    decide
  simp only [cost,pair,hp,av_mul,m_out,le_refl]



/-- Common forward and backward neighbors of root r and vertex u. -/
def fwd (r u : V) := G.av fun v => G.e u v * G.e r v
def rev (r u : V) := G.av fun v => G.e v u * G.e v r
def overlap (r u : V) := G.fwd r u + G.rev r u
def flip (r u : V) (z : ℝ) := if G.overlap r u ≤ G.m u then z else 1-z
def cut (r u : V) : Bool :=
  if G.color u = G.color r then decide (G.overlap r u ≤ G.m u)
  else decide (G.a r u = 1)
lemma fwd_nn (r u : V) : 0 ≤ G.fwd r u :=
  G.av_nonneg fun _ => mul_nonneg (G.enn _ _) (G.enn _ _)
lemma fwd_le (r u : V) : G.fwd r u ≤ G.m u := by
  exact G.av_mono fun v => mul_le_of_le_one_right (G.enn u v) (G.ele _ _)
lemma rev_nn (r u : V) : 0 ≤ G.rev r u :=
  G.av_nonneg fun _ => mul_nonneg (G.enn _ _) (G.enn _ _)
lemma rev_le (r u : V) : G.rev r u ≤ G.m u := by
  rw [← G.m_in u]; exact G.av_mono fun v => mul_le_of_le_one_right (G.enn v u) (G.ele _ _)
lemma overlap_diff {r u : V} (h : G.color u ≠ G.color r) : G.overlap r u = 0 := by
  have hf (v : V) : G.e u v * G.e r v = 0 := by
    rcases G.bit u v with h₁|h₁
    · simp [h₁]
    rcases G.bit r v with h₂|h₂
    · simp [h₂]
    exact (h (add_right_cancel ((G.forward _ _ h₁).symm.trans (G.forward _ _ h₂)))).elim
  have hb (v : V) : G.e v u * G.e v r = 0 := by
    rcases G.bit v u with h₁|h₁
    · simp [h₁]
    rcases G.bit v r with h₂|h₂
    · simp [h₂]
    exact (h ((G.forward _ _ h₁).trans (G.forward _ _ h₂).symm)).elim
  simp only [overlap,fwd,rev,hf,hb,av_const,add_zero]

lemma point_cut (r u v : V) :
    (if G.cut r u = G.cut r v then G.e u v else 0) =
      G.tag (G.color r + 1) u * G.e u v
      - G.e r u * G.e u v - G.e u v * G.e v r
      + G.e u v * G.flip r u (G.e r v) + G.e u v * G.flip r v (G.e u r) := by
  rcases G.bit u v with h|h
  · simp [h]
  have hc := G.forward u v h
  have huv : G.color v ≠ G.color u := by rw [hc]; exact neq1 _
  rcases three (G.color u) (G.color r) with hr|hr|hr
  · have nv : G.color v ≠ G.color r := by rwa [hr]
    have h1 : G.e v r = 0 := G.ez (by rw [hr,hc]; exact (neq2 _).symm)
    have h2 := G.ez_same hr
    have h3 := G.ez_same hr.symm
    have h4 : G.color u ≠ G.color r + 1 := by rw [hr]; exact (neq1 _).symm
    have ho := G.overlap_diff nv
    by_cases hu : G.overlap r u ≤ G.m u <;> rcases G.bit r v with hr'|hr' <;>
      simp [cut,tag,flip,a,h,h1,h2,h3,hr.symm,nv,hu,hr',ho,G.mnn] 
  · have hr' : G.color r = G.color v := hr.trans hc.symm
    have nu : G.color u ≠ G.color r := by rw [hr']; exact huv.symm
    have h1 : G.e r u = 0 := G.ez (by rw [hr]; exact (neq2 _).symm)
    have h2 := G.ez_same hr'
    have h3 := G.ez_same hr'.symm
    have h4 : G.color u ≠ G.color r + 1 := by rw [hr]; exact (neq2 _).symm
    have ho := G.overlap_diff nu
    by_cases hv : G.overlap r v ≤ G.m v <;> rcases G.bit u r with hx|hx <;>
      simp [cut,tag,flip,a,h,h1,h2,h3,h4,hr'.symm,nu,hv,hx,ho,G.mnn]
  · have nu : G.color u ≠ G.color r := by rw [hr]; exact (neq2 _).symm
    have nv : G.color v ≠ G.color r := by rw [hr,hc]; exact (neq1 _).symm
    have h1 : G.e u r = 0 := G.ez (by rw [hr]; exact neq1 _)
    have h2 : G.e r v = 0 := G.ez (by rw [hr,hc,plus3]; exact neq1 _)
    have h4 : G.color u = G.color r + 1 := by rw [hr,plus3]
    have ho := G.overlap_diff nu
    have ho' := G.overlap_diff nv
    have ht := G.triangle r u v
    rcases G.bit r u with hu|hu <;> rcases G.bit v r with hv|hv <;>
      simp [cut,tag,flip,a,h,h1,h2,h4,nv,hu,hv,ho,ho',G.mnn] at ht ⊢


def score (r u : V) := if G.overlap r u ≤ G.m u then G.overlap r u else 2*G.m u - G.overlap r u

lemma score_eq (r u : V) :
    (G.av fun v => G.e u v * G.flip r u (G.e r v)) +
    (G.av fun v => G.e v u * G.flip r u (G.e v r)) = G.score r u := by
  by_cases hh : G.overlap r u ≤ G.m u
  · simp only [flip,score,if_pos hh]; rfl
  · simp only [flip,score,if_neg hh,mul_sub,mul_one,av_sub,m_in,m_out]
    unfold overlap fwd rev; ring

lemma cost_eq (r : V) :
    G.cost (G.cut r) = G.edge/3 - (G.av fun u => G.e r u * G.m u) -
      (G.av fun u => G.m u * G.e u r) + (G.av fun u => G.score r u) := by
  have h1 : (G.av fun u => G.av fun v => G.tag (G.color r + 1) u * G.e u v) = G.edge / 3 := by
    simp only [av_mul,m_out]; exact G.pair_val _
  have h2 : (G.av fun u => G.av fun v => G.e r u * G.e u v) =
      (G.av fun u => G.e r u * G.m u) := by simp only [av_mul,m_out]
  have h3 : (G.av fun u => G.av fun v => G.e u v * G.e v r) =
      (G.av fun u => G.m u * G.e u r) := by
    rw [av_comm]; simp only [av_mul',m_in]
  have h4 : (G.av fun u => G.av fun v => G.e u v * G.flip r u (G.e r v)) +
      (G.av fun u => G.av fun v => G.e u v * G.flip r v (G.e u r)) =
      (G.av fun u => G.score r u) := by
    rw [G.av_comm (fun u v => G.e u v * G.flip r v (G.e u r)), ← av_add]
    exact G.av_congr (G.score_eq r)
  simp only [cost,point_cut,av_add,av_sub]
  rw [h1,h2,h3,add_assoc,h4]

def avgCost := G.av fun r => G.cost (G.cut r)
lemma avg_cost : G.avgCost = G.edge/3 - 2*G.mom + (G.av fun r => G.av fun u => G.score r u) := by
  have h1 : (G.av fun r => G.av fun u => G.e r u * G.m u) = G.mom := by
    rw [av_comm]; simp only [av_mul',m_in,mom,sq]
  have h2 : (G.av fun r => G.av fun u => G.m u * G.e u r) = G.mom := by
    rw [av_comm]; simp only [av_mul,m_out,mom,sq]
  simp only [avgCost,cost_eq,av_add,av_sub,av_const]
  rw [h1,h2]; ring

lemma avg_overlap : (G.av fun r => G.av fun u => G.overlap r u) = 2*G.mom := by
  have hf (u : V) : (G.av fun r => G.fwd r u) = G.av fun v => G.e u v * G.m v := by
    unfold fwd; rw [av_comm]; simp only [av_mul,m_in]
  have hb (u : V) : (G.av fun r => G.rev r u) = G.av fun v => G.e v u * G.m v := by
    unfold rev; rw [av_comm]; simp only [av_mul,m_out]
  have h1 : (G.av fun u => G.av fun v => G.e u v * G.m v) = G.mom := by
    rw [av_comm]; simp only [av_mul',m_in,mom,sq]
  have h2 : (G.av fun u => G.av fun v => G.e v u * G.m v) = G.mom := by
    rw [av_comm]; simp only [av_mul',m_out,mom,sq]
  rw [av_comm]
  simp only [overlap,av_add,hf,hb]
  rw [h1,h2]; ring


def s (u : V) := (Real.sqrt (G.m u))⁻¹
def mix := G.av fun r => G.av fun u => G.fwd r u * G.rev r u * G.s u ^ 2

lemma score_bound (r u : V) :
    G.score r u ≤ 2*G.overlap r u - 4*(G.fwd r u * G.rev r u * G.s u ^ 2) := by
  have hf := G.fwd_le r u
  have hb := G.rev_le r u
  have hf' := G.fwd_nn r u
  have hb' := G.rev_nn r u
  rcases (G.mnn u).eq_or_lt with hm|hm
  · have hf0 : G.fwd r u = 0 := by linarith
    have hb0 : G.rev r u = 0 := by linarith
    simp [score,overlap,hf0,hb0,←hm]
  have hov : G.overlap r u ≤ 2*G.m u := by unfold overlap; linarith
  have hov' : 0 ≤ G.overlap r u := add_nonneg hf' hb'
  have sq : 4*(G.fwd r u * G.rev r u) ≤ G.overlap r u ^ 2 := by
    unfold overlap; nlinarith only [sq_nonneg (G.fwd r u - G.rev r u)]
  rw [le_sub_comm, s, inv_pow, Real.sq_sqrt hm.le, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hm]
  unfold score
  split
  next h => nlinarith only [sq, mul_nonneg hov' (sub_nonneg.mpr h)]
  next h => nlinarith only [sq, mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hov)]

lemma avg_bound : G.avgCost ≤ G.edge/3 + 2*G.mom - 4*G.mix := by
  have h := G.av_mono fun r => G.av_mono (G.score_bound r)
  simp only [av_sub,av_mul] at h
  rw [G.avg_overlap] at h
  rw [G.avg_cost]
  unfold mix
  linarith only [h]

lemma av_prod (f g : V → ℝ) :
    G.av f * G.av g = G.av (fun i => G.av fun j => f i * g j) := by
  simp only [av_mul,av_mul']

lemma av_swap (K : V → V → V → V → ℝ) :
    (G.av fun r => G.av fun u => G.av fun b => G.av fun c => K r u b c) =
    G.av fun b => G.av fun c => G.av fun r => G.av fun u => K r u b c := by
  calc
    _ = G.av (fun r => G.av fun b => G.av fun u => G.av fun c => K r u b c) :=
      G.av_congr fun r => G.av_comm _
    _ = G.av (fun b => G.av fun r => G.av fun u => G.av fun c => K r u b c) := G.av_comm _
    _ = G.av (fun b => G.av fun r => G.av fun c => G.av fun u => K r u b c) :=
      G.av_congr fun b => G.av_congr fun r => G.av_comm _
    _ = _ := G.av_congr fun b => G.av_comm _

/-- The directed two-edge path c → u → b. -/
def fork (u b c : V) := G.e u b * G.e c u
def P (b c : V) := G.av fun u => G.fork u b c
def Q (b c : V) := G.av fun u => G.fork u b c * G.s u
def R (b c : V) := G.av fun u => G.fork u b c * G.s u ^ 2

lemma mix_eq : G.mix = G.av fun b => G.av fun c => G.P b c * G.R b c := by
  let K (r u b c : V) := G.fork r b c * (G.fork u b c * G.s u ^ 2)
  have he (r u : V) : G.fwd r u * G.rev r u * G.s u ^ 2 =
      G.av fun b => G.av fun c => K r u b c := by
    unfold fwd rev
    rw [mul_assoc, ← G.av_mul' (fun v => G.e v u * G.e v r) (G.s u ^ 2), av_prod]
    apply G.av_congr; intro b
    apply G.av_congr; intro c
    unfold K fork; ring
  unfold mix
  simp only [he]
  rw [G.av_swap K]
  exact G.av_congr fun b => G.av_congr fun c => (G.av_prod _ _).symm

lemma fork_nn (u b c : V) : 0 ≤ G.fork u b c := mul_nonneg (G.enn _ _) (G.enn _ _)
lemma cauchy (b c : V) : G.Q b c ^ 2 ≤ G.P b c * G.R b c := by
  have hp (r u : V) :
      2*((G.fork r b c * G.s r)*(G.fork u b c * G.s u)) ≤
      G.fork r b c * (G.fork u b c * G.s u ^ 2) +
      (G.fork r b c * G.s r ^ 2) * G.fork u b c := by
    have h := mul_nonneg (mul_nonneg (G.fork_nn r b c) (G.fork_nn u b c))
      (sq_nonneg (G.s r - G.s u))
    linarith only [h]
  have h := G.av_mono fun r => G.av_mono (hp r)
  simp only [av_add,av_mul,av_mul'] at h
  unfold Q P R
  linarith only [h]


def mask (b c : V) := G.tag (G.color b + 1) c - G.e b c

lemma mask_bit (b c : V) : G.mask b c = 0 ∨ G.mask b c = 1 := by
  rcases G.bit b c with h|h
  · by_cases hc : G.color c = G.color b + 1 <;> simp [mask,tag,h,hc]
  · simp [mask,tag,h,G.forward b c h]

lemma fork_mask (u b c : V) (hm : G.mask b c = 0) : G.fork u b c = 0 := by
  rcases G.bit u b with h|h
  · simp [fork,h]
  rcases G.bit c u with h'|h'
  · simp [fork,h']
  have hc : G.color c = G.color b + 1 := by
    rw [G.forward u b h,G.forward c u h',plus3]
  have ht := G.triangle c u b
  simp only [h',h,one_mul] at ht
  simp [mask,tag,hc,ht] at hm

lemma mask_cauchy (b c : V) (t : ℝ) :
    2*t*G.Q b c - t^2 * G.mask b c ≤ G.P b c * G.R b c := by
  have h := G.cauchy b c
  rcases G.mask_bit b c with hh|hh
  · have he : G.Q b c = 0 := by
      simp only [Q,fun u => G.fork_mask u b c hh,zero_mul,av_const]
    rw [hh,he]; rw [he] at h; linarith
  · rw [hh]; linarith only [h,sq_nonneg (G.Q b c - t)]

lemma part_prod (b : V) :
    G.part (G.color b + 1) =
      G.tag 0 b * G.part 1 + G.tag 1 b * G.part 2 + G.tag 2 b * G.part 0 := by
  unfold tag
  generalize G.color b = c
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 from (by revert c; decide)) with h|h|h <;>
    rw [h] <;> simp [show (0:ZMod 3) ≠ 2 by decide, show (1:ZMod 3) ≠ 2 by decide,
    show (2:ZMod 3) ≠ 0 by decide, show (2:ZMod 3) ≠ 1 by decide,
    show (1:ZMod 3)+1=2 by decide, show (2:ZMod 3)+1=0 by decide]

lemma mask_bound :
    (G.av fun b => G.av fun c => G.mask b c) ≤ 1/3 - G.edge := by
  have hh : (G.av fun b => G.part (G.color b+1)) =
      G.part 0 * G.part 1 + G.part 1 * G.part 2 + G.part 2 * G.part 0 := by
    simp only [G.part_prod,av_add,av_mul']; rfl
  have hs : G.part 0 * G.part 1 + G.part 1 * G.part 2 + G.part 2 * G.part 0 ≤ 1/3 := by
    have h : (G.part 0 + G.part 1 + G.part 2) ^ 2 = (1 : ℝ) ^ 2 :=
      congrArg (fun x : ℝ => x ^ 2) G.part_sum
    linarith only [sq_nonneg (G.part 0 - G.part 1), sq_nonneg (G.part 1 - G.part 2),
      sq_nonneg (G.part 2 - G.part 0), h]
  simp only [mask,av_sub,m_out]
  change (G.av fun b => G.part (G.color b+1)) - G.edge ≤ _
  rw [hh]
  linarith only [hs]


def powMoment := G.av fun u => G.m u * Real.sqrt (G.m u)

lemma pow_s (u : V) : G.m u ^ 2 * G.s u = G.m u * Real.sqrt (G.m u) := by
  rcases (G.mnn u).eq_or_lt with hm|hm
  · simp [← hm]
  have hp : 0 < Real.sqrt (G.m u) := Real.sqrt_pos.mpr hm
  rw [s, ← div_eq_mul_inv, div_eq_iff hp.ne', mul_assoc, ← sq, Real.sq_sqrt hm.le, sq]

lemma q_integral : (G.av fun b => G.av fun c => G.Q b c) = G.powMoment := by
  have h (u : V) : (G.av fun b => G.av fun c => G.fork u b c * G.s u) =
      G.m u * Real.sqrt (G.m u) := by
    simp only [fork,av_mul',av_mul,m_in,m_out]
    rw [← sq, G.pow_s]
  unfold Q powMoment
  calc
    _ = G.av (fun b => G.av fun u => G.av fun c => G.fork u b c * G.s u) :=
      G.av_congr fun b => G.av_comm _
    _ = G.av (fun u => G.av fun b => G.av fun c => G.fork u b c * G.s u) := G.av_comm _
    _ = _ := G.av_congr h

lemma mix_lower (t : ℝ) :
    2*t*G.powMoment - t^2 * (1/3 - G.edge) ≤ G.mix := by
  have h := G.av_mono fun b => G.av_mono fun c => G.mask_cauchy b c t
  simp only [av_sub,av_mul] at h
  rw [G.q_integral,←G.mix_eq] at h
  linarith only [h,mul_le_mul_of_nonneg_left G.mask_bound (sq_nonneg t)]

lemma tangent_sum (hm : ∀ u, G.m u ≤ 3/10) :
    2*G.mom - (19/10)*G.powMoment ≤ 9/1280 - (37/80)*G.edge := by
  have h (u : V) : 2 * G.m u ^ 2 - (19/10)*(G.m u * Real.sqrt (G.m u)) ≤
      9/1280 - (37/80)*G.m u := by
    rw [← mul_assoc]
    exact tangent23 _ _ (Real.sqrt_nonneg _) (hm u) (Real.sq_sqrt (G.mnn u))
  have ht := G.av_mono h
  simp only [av_sub,av_const,av_mul] at ht
  exact ht

/-- Weighted Erdős #23 for every proper 3-coloring with equal weighted degrees
into the two other colors at each vertex, regardless of the three class masses. -/
theorem exact_bound : ∃ χ : V → Bool, G.cost χ ≤ 1 / 25 := by
  by_cases he : G.edge/3 ≤ 1/25
  · exact G.low he
  by_cases hm : ∃ u, 3/10 ≤ G.m u
  · obtain ⟨u,hu⟩ := hm
    exact G.large u hu
  push Not at hm
  have ht := G.tangent_sum fun u => (hm u).le
  have hfinal : G.avgCost ≤ 1/25 := by
    apply finish23 (G.edge/3) _ (le_of_not_ge he)
    linarith only [G.avg_bound, G.mix_lower (19/80), ht]
  obtain ⟨r,hr⟩ := G.exists_av_le (fun r => G.cost (G.cut r)) _ hfinal
  exact ⟨G.cut r, hr⟩

end Graph
end
end LocalBalance23

#print axioms LocalBalance23.Graph.exact_bound

