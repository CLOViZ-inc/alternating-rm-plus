import WGeom
noncomputable section
namespace Two.Weighted
open Orbit GlobalRM Filter Topology Real
variable {m : ℕ} {a b : ℝ}
def Rm (m : ℕ) (a b : ℝ) (t : ℕ) := rad m (Pm m a b t)
def Sm (m : ℕ) (a b : ℝ) (t : ℕ) := rad m (Qm m a b t)
def Um (m : ℕ) (a b : ℝ) (t : ℕ) := Xm m a b t-a
def Vm (m : ℕ) (a b : ℝ) (t : ℕ) := Ym m a b t-b
def B (m : ℕ) := K m^2+2*K m
lemma kNN (m : ℕ) : 0 ≤ K m := by unfold K;positivity
lemma bNN (m : ℕ) : 0 ≤ B m := by unfold B K;positivity
lemma xUnit (m : ℕ) (a b : ℝ) (t : ℕ) : UnitI (Xm m a b t) := in01 (readValid _ _ (pmPos _ _ _ _))
lemma yUnit (m : ℕ) (a b : ℝ) (t : ℕ) : UnitI (Ym m a b t) := in01 (readValid _ _ (qmPos _ _ _ _))
lemma mpStep (hm : 0 < m) (a b : ℝ) (t : ℕ) :
    Move m (Pm m a b t) (Pm m a b (t+1)) (Vm m a b t) :=
  moveM hm _ _ _ (pmPos _ _ _ _) (stepP _ _ _ _)
lemma mqStep (hm : 0 < m) (a b : ℝ) (t : ℕ) :
    Move m (Qm m a b t) (Qm m a b (t+1)) (-Um m a b (t+1)) := by
  rw [Um,neg_sub];exact moveM hm _ _ _ (qmPos _ _ _ _) (stepQ _ _ _ _)
lemma incR (hm : 0 < m) (a b : ℝ) : Monotone (Rm m a b) :=
  monotone_nat_of_le_succ (fun t => (mpStep hm a b t).mono)
lemma incS (hm : 0 < m) (a b : ℝ) : Monotone (Sm m a b) :=
  monotone_nat_of_le_succ (fun t => (mqStep hm a b t).mono)
lemma compareM (hm : 0 < m) (ha : UnitI a) (hb : UnitI b) (n : ℕ) :
    Rm m a b n ≤ K m^2*Sm m a b n+2*K m ∧ Sm m a b n ≤ K m^2*Rm m a b n+2*K m := by
  let v := fun t => Um m a b t*Vm m a b t
  let f := fun t => Vm m a b t*(Xm m a b (t+1)-Xm m a b t)
  let g := fun t => -Um m a b (t+1)*(Ym m a b (t+1)-Ym m a b t)
  have c (t : ℕ) : |v t| ≤ 1 := by
    unfold v;rw [abs_mul]
    exact mul_le_one₀ (gapUnit (xUnit _ _ _ _) ha) (abs_nonneg _) (gapUnit (yUnit _ _ _ _) hb)
  have e (t : ℕ) : v (t+1)-v t=f t-g t := by dsimp [v,f,g,Um,Vm];ring
  have p := Bridge.balance (Rm m a b) (Sm m a b) v f g _ _ (kNN m) c e
    (fun t => (mpStep hm a b t).lo) (fun t => (mqStep hm a b t).hi) n
  have q := Bridge.balance (Sm m a b) (Rm m a b) (fun t => -v t) g f _ 1 (kNN m)
    (fun t => by rw [abs_neg];exact c t) (fun t => by dsimp;linarith only [e t])
    (fun t => (mqStep hm a b t).lo) (fun t => (mpStep hm a b t).hi) n
  have r0 : Rm m a b 0=0 := by change rad m (fun _ => 0) = 0;simp [rad]
  have s0 : Sm m a b 0=0 := by change rad m (fun _ => 0) = 0;simp [rad]
  rw [r0,s0] at p q
  constructor <;> linarith
def SmallM (m : ℕ) (a b : ℝ) := ∃ C, ∀ n, Rm m a b n+Sm m a b n ≤ C
lemma largeM (hm : 0 < m) (ha : UnitI a) (hb : UnitI b) (h : ¬SmallM m a b) :
    Tendsto (Rm m a b) atTop atTop ∧ Tendsto (Sm m a b) atTop atTop := by
  constructor
  · apply (incR hm a b).tendsto_atTop_atTop
    intro C
    by_contra! he
    exact h ⟨C+K m^2*C+2*K m,fun n => by linarith only [(compareM hm ha hb n).2,he n,
                      mul_le_mul_of_nonneg_left (he n).le (sq_nonneg (K m))]⟩
  · apply (incS hm a b).tendsto_atTop_atTop
    intro C
    by_contra! he
    exact h ⟨C+K m^2*C+2*K m,fun n => by linarith only [(compareM hm ha hb n).1,he n,
                      mul_le_mul_of_nonneg_left (he n).le (sq_nonneg (K m))]⟩
def Reach (m : ℕ) (a b : ℝ) :=
  Tendsto (Xm m a b) atTop (𝓝 a) ∧ Tendsto (Ym m a b) atTop (𝓝 b)
lemma smallReach (hm : 0 < m) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (h : SmallM m a b) : Reach m a b := by
  obtain ⟨C,hc⟩ := h
  have hr : BddAbove (Set.range (Rm m a b)) :=
    ⟨C,by rintro _ ⟨i,rfl⟩;exact (le_add_of_nonneg_right (radNN _ _)).trans (hc i)⟩
  have hs : BddAbove (Set.range (Sm m a b)) :=
    ⟨C,by rintro _ ⟨i,rfl⟩;exact (le_add_of_nonneg_left (radNN _ _)).trans (hc i)⟩
  have hc' := (sqCostLimit (tendsto_atTop_ciSup (incR hm a b) hr)).add
    (sqCostLimit (tendsto_atTop_ciSup (incS hm a b) hs))
  rw [zero_add] at hc'
  have g (t : ℕ) : side a (Vm m a b t)+side b (-Um m a b (t+1)) ≤
      √(Rm m a b (t+1)^2-Rm m a b t^2)+√(Sm m a b (t+1)^2-Sm m a b t^2) := by
    obtain ⟨i,hi⟩ := best a (Vm m a b t)
    obtain ⟨j,hj⟩ := best b (-Um m a b (t+1))
    rw [hi,hj]
    have p := mpStep hm a b t
    have q := mqStep hm a b t
    have u := p.gain i;have l := q.gain j;have j' := p.pos
    simp only [Rm,Sm,Um,Vm,Xm,Ym] at u l j' ⊢
    linarith only [u,l,j']
  have hv := sideLimit (Vm m a b) a ha _ hc' fun t =>
    (le_add_of_nonneg_right (sideNonneg b (-Um m a b (t+1)) hb)).trans (g t)
  have hu := sideLimit (fun t => -Um m a b (t+1)) b hb _ hc' fun t =>
    (le_add_of_nonneg_left (sideNonneg a (Vm m a b t) ha)).trans (g t)
  constructor
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [Function.comp_def,Um] using hu.neg.add_const a
  · simpa [Vm] using hv.add_const b
end Two.Weighted
