import TwoCases
noncomputable section
namespace Two
open Orbit GlobalRM Finset Filter Topology
def index (i : Bool) : ℝ := if i then 1 else 0
def normal (a b : ℝ) : Game := fun i j => (index i-a)*(index j-b)
def flip (e i : Bool) := if e then !i else i
def Scale (A B : Game) (e : Bool) (k d : ℝ) : Prop :=
  ∀ i j, A i j = k * B (flip e i) j + d
lemma flipflip (e i : Bool) : flip e (flip e i) = i := by cases e <;> simp [flip]
lemma flipSum (e : Bool) (f : Bool → ℝ) : (∑ i, f (flip e i)) = ∑ i, f i := by
  cases e <;> simp [flip,Fintype.sum_bool,add_comm]
lemma normMix (p q : Vec) (e : Bool) {k : ℝ} (hk : 0 < k)
    (hp : ∀ i, p i = k*q (flip e i)) (i : Bool) : mix p i = mix q (flip e i) := by
  have h : ∑ j, p j = k*∑ j, q j := by
    simp_rw [hp,← mul_sum,flipSum]
  unfold mix GlobalRM.read
  rw [h,hp]
  simp only [mul_eq_zero,hk.ne',false_or,uni]
  split
  · rfl
  · exact mul_div_mul_left _ _ hk.ne'
lemma payRow {A B : Game} {e : Bool} {k d : ℝ} (h : Scale A B e k d)
    (z : Vec) (hz : valid z) (i : Bool) :
    (∑ j, A i j * z j) = k * (∑ j, B (flip e i) j * z j) + d := by
  simp_rw [h i, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hz.2,mul_one]
lemma payCol {A B : Game} {e : Bool} {k d : ℝ} (h : Scale A B e k d)
    (u v : Vec) (hu : ∀ i, u i = v (flip e i)) (hv : valid v) (j : Bool) :
    (∑ i, u i * A i j) = k * (∑ i, v i * B i j) + d := by
  calc
    _ = ∑ i, (fun i => k*(v i*B i j)+d*v i) (flip e i) :=
      sum_congr rfl fun i _ => by rw [hu,h i];ring
    _ = _ := by rw [flipSum e (fun i => k*(v i*B i j)+d*v i)];simp only [sum_add_distrib,← mul_sum,hv.2,mul_one]
lemma payBoth {A B : Game} {e : Bool} {k d : ℝ} (h : Scale A B e k d)
    (u v z : Vec) (hu : ∀ i, u i = v (flip e i)) (hv : valid v) (hz : valid z) :
    pay A u z = k * pay B v z + d := by
  rw [Orbit.transpose, Orbit.transpose B]
  simp_rw [payCol h u v hu hv,mul_add,mul_left_comm _ k,sum_add_distrib,
    ← mul_sum,← sum_mul,hz.2,one_mul]
lemma scale_clip (p g u v k : ℝ) (hk : 0 < k) (a : p = k*u) (b : g = k*v) :
    max 0 (p+g) = k * max 0 (u+v) := by
  rw [a,b,← mul_add,mul_max_of_nonneg _ _ hk.le,mul_zero]

theorem transferState {A B : Game} {e : Bool} {k d : ℝ} (h : Scale A B e k d)
    (hk : 0 < k) (t : ℕ) :
    (∀ i, P A t i = k*P B t (flip e i)) ∧ (∀ j, Q A t j = k*Q B t j) := by
  induction t with
  | zero => simp [P,Q,state]
  | succ t ih =>
    have hx : ∀ i, x A t i = x B t (flip e i) := normMix _ _ _ hk ih.1
    have hy : y A t = y B t := funext (normMix (Q A t) (Q B t) false hk ih.2)
    have hp : ∀ i, P A (t+1) i = k*P B (t+1) (flip e i) := by
      intro i
      change max 0 (P A t i + row A (x A t) (y A t) i) =
        k*max 0 (P B t (flip e i) + row B (x B t) (y B t) (flip e i))
      apply scale_clip _ _ _ _ _ hk (ih.1 i)
      unfold row
      rw [hy,payRow h _ (stateY B t),payBoth h _ _ _ hx (stateX B t) (stateY B t)]
      ring
    have hx' : ∀ i, x A (t+1) i = x B (t+1) (flip e i) := normMix _ _ _ hk hp
    refine ⟨hp, fun j => ?_⟩
    change max 0 (Q A t j + col A (x A (t+1)) (y A t) j) =
      k * max 0 (Q B t j + col B (x B (t+1)) (y B t) j)
    apply scale_clip _ _ _ _ _ hk (ih.2 j)
    unfold col
    rw [hy,payCol h _ _ hx' (stateX B (t+1)),payBoth h _ _ _ hx' (stateX B _) (stateY B t)]
    ring

theorem transferGap {A B : Game} {e : Bool} {k d : ℝ} (h : Scale A B e k d)
    (hk : 0 < k) (w : ℕ → ℝ) (n : ℕ) (hw : ∀ t, 0 ≤ w t) (hn : 0 < weight w n) :
    gap A w n = k * gap B w n := by
  have hx (t : ℕ) : ∀ i, x A t i = x B t (flip e i) :=
    normMix _ _ e hk (transferState h hk t).1
  have hy : y A = y B := by
    funext t j
    exact normMix _ _ false hk (transferState h hk t).2 j
  have hx' (i : Bool) : avg w n (x A) i = avg w n (x B) (flip e i) := by
    simp only [avg,hx]
  let f (M : Game) := reward M (avg w n (x M)) (avg w n (y M))
  have eq (i j : Bool) : f A (i,j) = k*f B (flip e i,j) := by
    unfold f reward
    rw [hy,payRow h _ (avgValid w n _ hw hn (stateY B)),
        payCol h _ _ hx' (avgValid w n _ hw hn (stateX B))]
    ring
  change univ.sup' univ_nonempty (f A) = k*univ.sup' univ_nonempty (f B)
  apply le_antisymm
  · obtain ⟨⟨i,j⟩,_,u⟩ := exists_mem_eq_sup' univ_nonempty (f A)
    rw [u,eq]
    exact mul_le_mul_of_nonneg_left (le_sup' (f:=f B) (mem_univ _)) hk.le
  · obtain ⟨⟨i,j⟩,_,u⟩ := exists_mem_eq_sup' univ_nonempty (f B)
    rw [u,← flipflip e i,← eq]
    exact le_sup' (f:=f A) (mem_univ _)

theorem transferEndpoint {A B : Game} {e : Bool} {k d : ℝ} (h : Scale A B e k d)
    (hk : 0 < k) (hb : EndPoint B) : EndPoint A := by
  intro l
  have hl := (hb l).const_mul k
  rw [mul_zero] at hl
  apply hl.congr'
  obtain ⟨hw,_,hpos⟩ := admissible l
  filter_upwards [hpos] with n hn
  change k * ((n:ℝ)^((5:ℝ)/7)*gap B _ n) = _ * gap A _ n
  rw [transferGap h hk _ n hw hn.1]
  ring
end Two
#print axioms Two.transferState
#print axioms Two.transferGap
#print axioms Two.transferEndpoint
