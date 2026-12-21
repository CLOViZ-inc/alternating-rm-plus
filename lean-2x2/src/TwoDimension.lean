import TwoGroupRun
noncomputable section
namespace Two
open Filter Topology Orbit GlobalRM Finset

def DimensionLower (n : ℕ) : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype.card I = n)
    (M : I → I → ℚ), FullUnique (fun i j => (M i j:ℝ)) ∧ ∀ l : Bool,
      Tendsto (fun t : ℕ => (t:ℝ)^(5/7+ε)*gap (fun i j => (M i j:ℝ)) (wt l) t) atTop atTop

def evenBlocks (m : ℕ) (hm : 0 < m) : Blocks (Bool × Fin m) where
  g := Prod.fst
  size := fun _ => m
  pos _ := hm
  onto i := ⟨(i,⟨0,hm⟩),rfl⟩
  count f := by simp [Fintype.sum_prod_type]

def singleBlocks (m : ℕ) (hm : 0 < m) : Blocks (Option (Fin m)) where
  g := Option.isNone
  size := fun j => if j then 1 else m
  pos j := by cases j <;> simp [hm]
  onto j := by
    cases j
    · exact ⟨some ⟨0,hm⟩,rfl⟩
    · exact ⟨none,rfl⟩
  count f := by simp [Fintype.sum_option,Fintype.sum_bool,add_comm]

lemma equalRead (m : ℕ) (hm : 0 < m) (p : Vec) :
    massRead (fun _ => m) p = mix p := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  funext j
  simp only [massRead,mix,GlobalRM.read,uni,← mul_sum,mul_eq_zero,hp.ne',false_or]
  split
  · simp only [Fintype.card_bool,Nat.cast_ofNat]
    field_simp;ring
  · exact mul_div_mul_left _ _ hp.ne'

lemma equalState (m : ℕ) (hm : 0 < m) (A : Game) (n : ℕ) :
    groupedState (fun _ => m) A n = Orbit.state A n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [groupedState,ih,equalRead m hm,Orbit.state]

lemma evenGap (m : ℕ) (hm : 0 < m) [Nonempty (Fin m)] (A : Game) (w : ℕ → ℝ) (n : ℕ) :
    gap ((evenBlocks m hm).matrix A) w n = gap A w n := by
  rw [Blocks.gapEq]
  change groupedGap (fun _ => m) A w n = _
  have ex : gx (fun _ => m) A = x A := by
    funext t;rw [gx,equalRead m hm,equalState m hm];rfl
  have ey : gy (fun _ => m) A = y A := by
    funext t;rw [gy,equalRead m hm,equalState m hm];rfl
  rw [groupedGap,ex,ey];rfl

theorem evenLower (m : ℕ) (hm : 0 < m) : DimensionLower (2*m) := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  intro ε hε
  obtain ⟨k,hk,_,_,hd⟩ := rational_family ε hε
  obtain ⟨M,hM⟩ := qWitness k
  have ho := witnessOpen k hk
  let B := evenBlocks m hm
  refine ⟨Bool × Fin m,inferInstance,inferInstance,by simp,B.rational M,?_⟩
  rw [B.ratCast,show (fun i j => (M i j:ℝ)) = witness k by exact funext fun i => funext (hM i)]
  refine ⟨B.unique ⟨ho.1,ho.2.1⟩ ⟨ho.2.2.1,ho.2.2.2.1⟩,fun l => ?_⟩
  simp only [B,evenGap]
  obtain ⟨C,hc,lim⟩ := result.1 _ _ ho (witnessN k hk)
  have hp := mul_pos (factorPos l _ (deltaPos (1/2) (1/2-1/k))) hc
  apply lower _ _ _ _ hd (half_pos hp)
  exact ((tendsto_order.1 (lim l)).1 _ (half_lt_self hp)).mono fun _ H => H.le

def cluster (m : ℕ) := fun j : Bool => if j then 1 else m
def WeightedLower (m : ℕ) : Prop := ∀ ε : ℝ, 0 < ε →
    ∃ a b : ℚ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ ∀ l : Bool,
      Tendsto (fun t : ℕ => (t:ℝ)^(5/7+ε)*groupedGap (cluster m) (normal a b) (wt l) t) atTop atTop

theorem weightedReduction (m : ℕ) (hm : 0 < m) (h : WeightedLower m) :
    DimensionLower (m+1) := by
  intro ε hε
  obtain ⟨a,b,ha,ha',hb,hb',hl⟩ := h ε hε
  let M := fun i j : Bool => ((if i then (1:ℚ) else 0)-a)*((if j then (1:ℚ) else 0)-b)
  let B := singleBlocks m hm
  refine ⟨Option (Fin m),inferInstance,inferInstance,by simp,B.rational M,?_⟩
  have e : (fun i j => (M i j:ℝ)) = normal a b := by
    funext i j;cases i <;> cases j <;> simp [normal,index,M]
  rw [B.ratCast,e]
  refine ⟨B.unique ⟨by exact_mod_cast ha,by exact_mod_cast ha'⟩
    ⟨by exact_mod_cast hb,by exact_mod_cast hb'⟩,fun l => ?_⟩
  simp only [B.gapEq]
  exact hl l
end Two
#print axioms Two.evenLower
#print axioms Two.weightedReduction
