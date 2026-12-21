import TwoGlobal
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

/-- One explicit bound with neither a free correction nor a presumed last-iterate limit. -/
def SignedError (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, |inc (Z a b) t| ≤ C * scaleError a b t

namespace Far
variable {a b : ℝ}
theorem signedOfSum (h : Far a b) (g : SmallErrors a b) : SignedError a b := by
  obtain ⟨C,hc,he⟩ := g
  refine ⟨C,hc,?_⟩
  filter_upwards [he,h.valid] with n hn hv
  exact (totalError _ _ _ hv.2.2.2.2.1).trans hn

theorem limitZ (h : Far a b) (g : SignedError a b) :
    ∃ z : ℝ, Tendsto (Z a b) atTop (𝓝 z) := by
  obtain ⟨C,hc,he⟩ := g
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((h.hl.eventually (eventually_ge_atTop 1)).and he)
  let l := L a b
  have hh (n : ℕ) := hm (n+m) (Nat.le_add_left _ _)
  have hp (n : ℕ) : 0 < l (n+m) := zero_lt_one.trans_le (hh n).1
  have e := Bridge.positive_from_drift (fun n => Z a b (n+m)) (fun _ => 0)
    (fun n => small l (n+m)) (fun n => logStep l (n+m)) C hc
    (fun n => Real.rpow_pos_of_pos (hp n) _)
    ((tendsto_add_atTop_iff_nat m).mpr (smallLimit h.hl)) tendsto_const_nhds
    (fun n => by dsimp only; rw [Nat.add_right_comm n 1 m]; exact logStepEq (hp n) ((hp n).trans (strictL h.op _)))
    (fun n => by dsimp only; rw [Nat.add_right_comm n 1 m]; exact smallRatio h.op _ (hh n).1)
    (fun n => by
      dsimp only;rw [Nat.add_right_comm n 1 m,sub_zero,sub_zero,mul_assoc]
      exact (hh n).2)
  obtain ⟨K,hK,hl⟩ := e
  refine ⟨log K,(tendsto_add_atTop_iff_nat m).mp ?_⟩
  simpa only [log_exp] using hl.log hK.ne'

theorem tailOfZ (h : Far a b) {z : ℝ} (e : Tendsto (Z a b) atTop (𝓝 z)) : Tail a b :=
  h.lastOfBound (((tendsto_order.1 e).2 (z+1) (by linarith)).mono fun _ g => g.le)
theorem fluxOfZ (h : Far a b) {z : ℝ} (e : Tendsto (Z a b) atTop (𝓝 z)) :
    Tendsto (flux (L a b) (power a b)) atTop (𝓝 (exp (limitCorr a b + z))) := by
  apply ((h.tailOfZ e).corrLimit.add e).rexp.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [corr,sub_add_cancel,logFlux,exp_log (fluxPositive h.op _ n hn)]

theorem productOfZ (h : Far a b) {z : ℝ} (e : Tendsto (Z a b) atTop (𝓝 z)) :
    Tendsto (fun t => J a b t * R (normal a b) t ^ alpha a * S (normal a b) t ^ alpha b)
      atTop (𝓝 (exp z)) := by
  have lim := (e.add h.angleSmall).rexp
  rw [add_zero] at lim
  apply lim.congr'
  filter_upwards [h.valid,h.jpositive] with t ht hj
  simp only [Z,sub_add_cancel,exp_add,exp_log hj,Real.rpow_def_of_pos ht.1,
    Real.rpow_def_of_pos ht.2.1,mul_comm (alpha a),mul_comm (alpha b)]

theorem driftOfSigned (h : Far a b) (g : SignedError a b) :
    Drift (L a b) (power a b) := by
  obtain ⟨z,e⟩ := h.limitZ g
  exact ⟨_,exp_pos _,h.fluxOfZ e⟩
end Far

def Target : Prop := ∀ a b : ℝ, OpenPair a b → N (normal a b) a b → SignedError a b

theorem fromTarget (g : Target) :
    NormalLaw ∧ (∀ A : Game, EndPoint A) ∧ Sharp ∧ QuarterLaw :=
  fromDrift fun a b ho hn => Far.driftOfSigned ⟨ho,hn⟩ (g a b ho hn)

theorem fixedTarget (g : SignedError (1/4) (1/4)) :
    QuarterLaw ∧ ∀ l : Bool, Tendsto (fun n : ℕ => (n:ℝ)*Gap counter l n) atTop atTop := by
  have ho : OpenPair (1/4) (1/4) := by norm_num [OpenPair]
  have e := Far.driftOfSigned ⟨ho,counterN⟩ g
  rw [show power (1/4) (1/4) = 4 by norm_num [power]] at e
  have q := counterFromDrift e
  exact ⟨q,noInverse q⟩
end Two
#print axioms Two.Far.limitZ
#print axioms Two.Far.productOfZ
#print axioms Two.fromTarget
#print axioms Two.fixedTarget
