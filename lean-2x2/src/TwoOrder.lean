import TwoBarrier
noncomputable section
namespace Two
open Filter Topology Real
abbrev SeqR := ℕ → ℝ
def O (r : SeqR) (d : ℕ) (f : SeqR) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |f n| ≤ C*|r n|^d

namespace O
variable {r f g a b : SeqR} {d i j : ℕ}
theorem congr (h : O r d f) (e : ∀ᶠ n in atTop, f n = g n) : O r d g := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [h,e] with n hn he
  exact he ▸ hn
theorem ringEq (h : O r d f) (e : ∀ n, f n = g n) : O r d g := h.congr (Eventually.of_forall e)
theorem add (h : O r d f) (k : O r d g) : O r d (fun n => f n + g n) := by
  obtain ⟨A,ha,u⟩ := h
  obtain ⟨B,hb,v⟩ := k
  refine ⟨A+B,add_pos ha hb,?_⟩
  filter_upwards [u,v] with n hn kn
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hn kn)
theorem neg (h : O r d f) : O r d (fun n => -f n) := by simpa [O] using h
theorem sub (h : O r d f) (k : O r d g) : O r d (fun n => f n - g n) :=
  (h.add k.neg).ringEq fun _ => (sub_eq_add_neg _ _).symm
theorem mul (h : O r i f) (k : O r j g) : O r (i+j) (fun n => f n * g n) := by
  obtain ⟨A,ha,u⟩ := h
  obtain ⟨B,hb,v⟩ := k
  refine ⟨A*B,mul_pos ha hb,?_⟩
  filter_upwards [u,v] with n hn kn
  rw [abs_mul,pow_add]
  exact (mul_le_mul hn kn (abs_nonneg _) (by positivity)).trans_eq (by ring)
theorem sq (h : O r i f) : O r (i+i) (fun n => f n ^ 2) :=
  (h.mul h).ringEq fun n => (pow_two (f n)).symm
theorem bd {L : ℝ} (h : Tendsto f atTop (𝓝 L)) : O r 0 f := by
  refine ⟨|L|+1,by positivity,?_⟩
  filter_upwards [(tendsto_order.1 h.abs).2 (|L|+1) (by linarith)] with n hn
  simpa using hn.le
theorem cn (a : ℝ) : O r 0 (fun _ => a) := bd tendsto_const_nhds
theorem zero (r : SeqR) (d : ℕ) : O r d (fun _ => 0) :=
  ⟨1,one_pos,Eventually.of_forall fun n => by rw [abs_zero];positivity⟩
theorem scale (h : O r d f) (k : ℝ) : O r d (fun n => k*f n) :=
  by simpa using (cn k).mul h
theorem times (h : O r d f) (k : O r 0 g) : O r d (fun n => f n*g n) := h.mul k
theorem div (h : O r d f) {u : ℝ} (k : Tendsto g atTop (𝓝 u)) (hu : u ≠ 0) :
    O r d (fun n => f n/g n) :=
  (h.times (bd (k.inv₀ hu))).ringEq fun _ => (div_eq_mul_inv _ _).symm
theorem weaken (h : O r i f) (hr : Tendsto r atTop (𝓝 0)) (hj : j ≤ i) : O r j f := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [h,(tendsto_order.1 hr.abs).2 1 (by norm_num)] with n hn he
  exact hn.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (abs_nonneg _) he.le hj) hc.le)
theorem bounded (h : O r i f) (hr : Tendsto r atTop (𝓝 0)) : O r 0 f :=
  h.weaken hr (Nat.zero_le _)
theorem diffMul (h : O r i (fun n => f n-g n)) (k : O r j (fun n => a n-b n))
    (ha : O r j a) (hg : O r i g) :
    O r (i+j) (fun n => f n*a n - g n*b n) :=
  ((h.mul ha).add (hg.mul k)).ringEq fun t => by ring

theorem mixed {e : ℕ} (h : O r (i+e) (fun n => f n-g n))
    (k : O r (j+e) (fun n => a n-b n)) (ha : O r j a) (hg : O r i g) :
    O r (i+j+e) (fun n => f n*a n - g n*b n) := by
  have t := h.mul ha
  have u := hg.mul k
  rw [show i+e+j=i+j+e by omega] at t
  rw [← Nat.add_assoc] at u
  exact (t.add u).ringEq fun _ => by ring
end O

structure Near (r : SeqR) (i : ℕ) (f g : SeqR) : Prop where
  a : O r i f
  b : O r i g
  e : O r (i+1) (fun n => f n - g n)
namespace Near
variable {r f g a b : SeqR} {i j : ℕ}
theorem mul (h : Near r i f g) (k : Near r j a b) :
    Near r (i+j) (fun n => f n*a n) (fun n => g n*b n) :=
  ⟨h.a.mul k.a,h.b.mul k.b,O.mixed (e:=1) h.e k.e k.a h.b⟩
theorem add (h : Near r i f g) (k : Near r i a b) :
    Near r i (fun n => f n+a n) (fun n => g n+b n) :=
  ⟨h.a.add k.a,h.b.add k.b,(h.e.add k.e).ringEq fun _ => by ring⟩
theorem sub (h : Near r i f g) (k : Near r i a b) :
    Near r i (fun n => f n-a n) (fun n => g n-b n) :=
  ⟨h.a.sub k.a,h.b.sub k.b,(h.e.sub k.e).ringEq fun _ => by ring⟩
theorem scale (h : Near r i f g) (c : ℝ) :
    Near r i (fun n => c*f n) (fun n => c*g n) :=
  ⟨h.a.scale _,h.b.scale _,(h.e.scale c).ringEq fun _ => by ring⟩
theorem sq (h : Near r i f g) :
    Near r (i+i) (fun n => f n^2) (fun n => g n^2) :=
  ⟨h.a.sq,h.b.sq,(h.mul h).e.ringEq fun _ => by ring⟩
theorem const (r : SeqR) (v : ℝ) : Near r 0 (fun _ => v) (fun _ => v) :=
  ⟨O.cn _,O.cn _,(O.zero r _).ringEq fun _ => by ring⟩
theorem self (hf : O r i f) : Near r i f f :=
  ⟨hf,hf,(O.zero r _).ringEq fun _ => by ring⟩
theorem inv {v : ℝ} (h : Near r 0 f g)
    (hf : Tendsto f atTop (𝓝 v)) (hg : Tendsto g atTop (𝓝 v)) (hv : v ≠ 0) :
    Near r 0 (fun n => (f n)⁻¹) (fun n => (g n)⁻¹) := by
  refine ⟨O.bd (hf.inv₀ hv),O.bd (hg.inv₀ hv),?_⟩
  apply (((h.e.neg).div hf hv).div hg hv).congr
  filter_upwards [hf.eventually_ne hv,hg.eventually_ne hv] with n h' k'
  field_simp
end Near
end Two
