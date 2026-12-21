import TwoRate
noncomputable section
namespace Two
open Filter Topology Real Orbit GlobalRM

def limitCorr (a b : ℝ) :=
  log (c a) + log (c b) - (1+alpha a)*log (1/(2*radial a)) -
    (1+alpha b)*log (1/(2*radial b))

lemma corrIdentity (a b : ℝ) (t : ℕ) (hr : 0 < R (normal a b) t)
    (hs : 0 < S (normal a b) t) (hl : 0 < L a b t) (hd : 0 < inc (L a b) t)
    (hj : 0 < J a b t) :
    corr a b t = log (inc (L a b) t/(k a b t^2*J a b t)) +
    (log (c a) + log (c b)) - (1+alpha a)*log (R (normal a b) t/L a b t) -
    (1+alpha b)*log (S (normal a b) t/L a b t) + angle a b t := by
  have x := div_pos (cpos a) hr
  have y := div_pos (cpos b) hs
  have z := mul_pos x y
  rw [corr,logFlux,flux,Z,power_eq,log_mul hd.ne' (rpow_pos_of_pos hl _).ne',
    log_rpow hl,k,mul_pow,p,q,sq_sqrt x.le,sq_sqrt y.le,
    log_div hd.ne' (mul_pos z hj).ne',log_mul z.ne' hj.ne',
    log_mul x.ne' y.ne',log_div (cpos a).ne' hr.ne',log_div (cpos b).ne' hs.ne',
    log_div hr.ne' hl.ne',log_div hs.ne' hl.ne']
  ring
namespace Tail
variable {a b : ℝ}
theorem corrLimit (h : Tail a b) : Tendsto (corr a b) atTop (𝓝 (limitCorr a b)) := by
  have r := h.split.1.log (div_pos one_pos (mul_pos (by norm_num) (radpos _))).ne'
  have s := h.split.2.log (div_pos one_pos (mul_pos (by norm_num) (radpos _))).ne'
  have g := (h.stepRatio.log one_ne_zero).add_const (log (c a)+log (c b))
  have e := ((g.sub (r.const_mul (1+alpha a))).sub (s.const_mul (1+alpha b))).add h.angleSmall
  rw [log_one,zero_add,add_zero] at e
  apply e.congr'
  filter_upwards [h.valid,h.jpos,h.hl.eventually (eventually_gt_atTop 0)] with t ht hj hl
  exact (corrIdentity _ _ _ ht.1 ht.2.1 hl (sub_pos.mpr (strictL h.op t)) hj).symm

theorem checks (h : Tail a b) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ᶠ n in atTop, remainder a b n ≤ C * scaleError a b n) :
    ∃ B : ℝ, Checks a b B := by
  let M := |limitCorr a b|+1
  refine ⟨max M C,le_max_of_le_right hc,?_,?_,fun _ => ⟨_,h.corrLimit⟩⟩
  · have k : |limitCorr a b| < M := by unfold M;linarith
    exact ((tendsto_order.1 h.corrLimit.abs).2 M k).mono fun _ u => le_max_of_le_left u.le
  · filter_upwards [he,h.hl.eventually (eventually_gt_atTop 0)] with t et lt
    have hlog := Real.log_lt_log lt (strictL h.op t)
    exact et.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (rpow_pos_of_pos lt _).le (sub_nonneg.mpr hlog.le)))
end Tail

def SmallErrors (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, remainder a b n ≤ C * scaleError a b n

def AnalyticTail : Prop := ∀ a b : ℝ, OpenPair a b → N (normal a b) a b →
    Tendsto (X (normal a b)) atTop (𝓝 a) ∧
    Tendsto (Y (normal a b)) atTop (𝓝 b) ∧ SmallErrors a b

theorem fromTail (he : AnalyticTail) :
    NormalLaw ∧ (∀ A : Game, EndPoint A) ∧ Sharp ∧ QuarterLaw := by
  apply finish
  intro a b ho hn
  obtain ⟨hx,hy,C,hc,h⟩ := he a b ho hn
  exact Tail.checks ⟨⟨ho,hn⟩,hx,hy⟩ hc h

theorem quarterTail
    (hx : Tendsto (X counter) atTop (𝓝 (1/4)))
    (hy : Tendsto (Y counter) atTop (𝓝 (1/4))) (he : SmallErrors (1/4) (1/4)) :
    QuarterLaw ∧ ∀ l : Bool, Tendsto (fun n : ℕ => (n:ℝ)*Gap counter l n) atTop atTop := by
  obtain ⟨C,hc,h⟩ := he
  have ho : OpenPair (1/4) (1/4) := by norm_num [OpenPair]
  exact fixedRemaining (Tail.checks ⟨⟨ho,counterN⟩,hx,hy⟩ hc h)
end Two
#print axioms Two.Tail.corrLimit
#print axioms Two.fromTail
