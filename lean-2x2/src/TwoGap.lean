import TwoEntry
import TwoAbel
noncomputable section
namespace Two
open Filter Topology Finset GlobalRM Orbit

def side (a v : ℝ) := max ((1-a)*v) (-a*v)
def phi (a b u v : ℝ) := side a v + side b (-u)
def U (a b : ℝ) (t : ℕ) := X (normal a b) t - a
def V (a b : ℝ) (t : ℕ) := Y (normal a b) t - b
lemma sideNonneg (a v : ℝ) (h : 0 < a ∧ a < 1) : 0 ≤ side a v := by
  rcases le_total 0 v with hv|hv
  · exact le_max_of_le_left (mul_nonneg (sub_nonneg.mpr h.2.le) hv)
  · exact le_max_of_le_right (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h.1.le) hv)
lemma sidePos (a v : ℝ) (h : 0 < a ∧ a < 1) (hv : v ≠ 0) : 0 < side a v := by
  rcases lt_or_gt_of_ne hv with p|p
  · exact lt_max_of_lt_right (mul_pos_of_neg_of_neg (neg_neg_of_pos h.1) p)
  · exact lt_max_of_lt_left (mul_pos (sub_pos.mpr h.2) p)
lemma phiPos (a b u v : ℝ) (h : OpenPair a b) (hne : u ≠ 0 ∨ v ≠ 0) :
    0 < phi a b u v := by
  obtain ⟨a1,a2,b1,b2,_⟩ := h
  rcases hne with hu|hv
  · exact add_pos_of_nonneg_of_pos (sideNonneg _ _ ⟨a1,a2⟩)
      (sidePos _ _ ⟨b1,b2⟩ (neg_ne_zero.mpr hu))
  · exact add_pos_of_pos_of_nonneg (sidePos _ _ ⟨a1,a2⟩ hv) (sideNonneg _ _ ⟨b1,b2⟩)
lemma sideHom (a v k : ℝ) (hk : 0 ≤ k) : side a (k*v) = k*side a v := by
  simp only [side,mul_max_of_nonneg _ _ hk,mul_left_comm k]
lemma phiHom (a b u v k : ℝ) (hk : 0 ≤ k) : phi a b (k*u) (k*v) = k*phi a b u v := by
  rw [phi,← mul_neg,sideHom _ _ _ hk,sideHom _ _ _ hk,phi,mul_add]
lemma best (a z : ℝ) : ∃ i, side a z = (index i-a)*z := by
  rcases le_total ((1-a)*z) (-a*z) with h|h
  · exact ⟨false,by rw [side,max_eq_right h];simp [index]⟩
  · exact ⟨true,max_eq_left h⟩
lemma bestLe (a z : ℝ) (i : Bool) : (index i-a)*z ≤ side a z := by
  cases i <;> simp [index,side]

lemma pureGap (a b : ℝ) (p q : Vec) (hp : valid p) (hq : valid q) (i j : Bool) :
    reward (normal a b) p q (i,j) =
      (index i-a)*(q true-b) + (index j-b)*(-(p true-a)) := by
  have h1 : p false = 1-p true := by linarith [mass hp]
  have h2 : q false = 1-q true := by linarith [mass hq]
  simp only [reward,Fintype.sum_bool,normal,h1,h2,index,if_true,Bool.false_eq_true,if_false]
  ring

lemma bestGap (a b : ℝ) (p q : Vec) (hp : valid p) (hq : valid q) :
    univ.sup' univ_nonempty (reward (normal a b) p q) = phi a b (p true-a) (q true-b) := by
  apply le_antisymm
  · obtain ⟨⟨i,j⟩,_,e⟩ := exists_mem_eq_sup' univ_nonempty (reward (normal a b) p q)
    rw [e,pureGap a b p q hp hq]
    exact add_le_add (bestLe _ _ _) (bestLe _ _ _)
  · obtain ⟨i,hi⟩ := best a (q true-b)
    obtain ⟨j,hj⟩ := best b (-(p true-a))
    rw [phi,hi,hj,← pureGap a b p q hp hq i j]
    exact le_sup' (f:=reward (normal a b) p q) (mem_univ _)
lemma avgSub (l : Bool) (n : ℕ) (z : ℕ → Vec) (a : ℝ) (hn : 0 < weight (wt l) n) :
    avg (wt l) n z true - a = Mean l (fun t => z t true-a) n := by
  unfold Mean avg
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
  rw [sub_div]
  have e : (∑ t ∈ range n, wt l t)*a/weight (wt l) n = a :=
    mul_div_cancel_left₀ _ hn.ne'
  rw [e]
theorem normalGap (a b : ℝ) (l : Bool) (n : ℕ) (hn : 0 < weight (wt l) n) :
    Gap (normal a b) l n = phi a b (Mean l (U a b) n) (Mean l (V a b) n) := by
  have hw := (admissible l).1
  unfold Gap gap
  rw [bestGap a b _ _ (avgValid _ _ _ hw hn (stateX _)) (avgValid _ _ _ hw hn (stateY _)),
      avgSub _ _ _ _ hn,avgSub _ _ _ _ hn]
  rfl
lemma sideCont {z : ℕ → ℝ} {v : ℝ} (h : Tendsto z atTop (𝓝 v)) (a : ℝ) :
    Tendsto (fun t => side a (z t)) atTop (𝓝 (side a v)) :=
  (h.const_mul (1-a)).max (h.const_mul (-a))

theorem gapLimit {a b d u v : ℝ} (hd : 0 < d) (hu : Scaled (partialSum (U a b)) d u)
    (hv : Scaled (partialSum (V a b)) d v) (l : Bool) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1-d)*Gap (normal a b) l n)
      atTop (𝓝 (factor l d * phi a b u v)) := by
  have lu := meanLimit _ hd hu l
  have lv := meanLimit _ hd hv l
  rw [← phiHom _ _ _ _ _ (factorPos _ _ hd).le]
  apply ((sideCont lv a).add (sideCont lu.neg b)).congr'
  filter_upwards [(admissible l).2.2] with n hn
  rw [normalGap a b l n hn.1,← phiHom _ _ _ _ _ (by positivity)]
  rfl
end Two
#print axioms Two.gapLimit
