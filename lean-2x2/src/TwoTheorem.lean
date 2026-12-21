import TwoRead
noncomputable section
namespace Two
open GlobalRM Orbit Filter Topology

def power (a b : ℝ) := 7/2 + 4*(a-1/2)^2 + 4*(b-1/2)^2
def delta (a b : ℝ) := 1/power a b
lemma powerLower (a b : ℝ) : 3 < power a b := by
  unfold power; nlinarith [sq_nonneg (a-1/2),sq_nonneg (b-1/2)]
lemma deltaPos (a b : ℝ) : 0 < delta a b :=
  one_div_pos.mpr (by linarith [powerLower a b])
lemma betaEq (a b : ℝ) : beta a b = 1 - delta a b := rfl

def Analytic : Prop := ∀ a b : ℝ, OpenPair a b → N (normal a b) a b →
    Regime a b (delta a b)
def NormalLaw : Prop := ∀ a b : ℝ, OpenPair a b → N (normal a b) a b →
    Rate a b (delta a b)

lemma ratePower {a b : ℝ} (h : Rate a b (delta a b)) (l : Bool) :
    PowerBound (Gap (normal a b) l) (beta a b) := by
  obtain ⟨C,hc,lim⟩ := h
  let K := factor l (delta a b)*C
  refine ⟨K+1,?_⟩
  have bound := (tendsto_order.1 (lim l)).2 (K+1) (by unfold K;linarith)
  obtain ⟨hw,_,hp⟩ := admissible l
  filter_upwards [bound,hp] with n hn he
  exact ⟨gapNN _ _ n hw he.1,hn.le⟩

theorem upperFromLaw (h : NormalLaw) (A : Game) : EndPoint A := by
  apply reduceUpper _ A
  intro a b hab _ _ hn l
  exact all_fixed _ (.inr ⟨a,b,hab.2.2.2.2,ratePower (h _ _ hab hn) l⟩)

def Sharp : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ M : Bool → Bool → ℚ, ∀ l : Bool,
    Tendsto (fun n : ℕ => (n:ℝ)^(5/7+ε)*Gap (fun i j => (M i j : ℝ)) l n) atTop atTop

theorem sharpFromLaw (h : NormalLaw) : Sharp := by
  intro ε he
  obtain ⟨m,hm,_,_,hd⟩ := rational_family ε he
  obtain ⟨M,hM⟩ := qWitness m
  obtain ⟨C,hc,lim⟩ := h _ _ (witnessOpen m hm) (witnessN m hm)
  refine ⟨M,fun l => ?_⟩
  have eq : (fun i j => (M i j : ℝ)) = witness m := funext fun i => funext (hM i)
  rw [eq]
  have hp := mul_pos (factorPos l _ (deltaPos (1/2) (1/2-1/m))) hc
  apply lower _ _ _ _ hd (half_pos hp)
  exact ((tendsto_order.1 (lim l)).1 _ (half_lt_self hp)).mono fun _ H => H.le

def QuarterLaw : Prop := ∃ C : ℝ, 0 < C ∧
    Tendsto (fun n : ℕ => (n:ℝ)^((3:ℝ)/4)*Gap counter false n) atTop (𝓝 C) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^((3:ℝ)/4)*Gap counter true n) atTop (𝓝 (2/5*C))

theorem fixedFromLaw (h : NormalLaw) : QuarterLaw := by
  have ho : OpenPair (1/4) (1/4) := by norm_num [OpenPair]
  obtain ⟨C,hc,lim⟩ := h _ _ ho counterN
  have e : delta (1/4) (1/4) = 1/4 := by norm_num [delta,power]
  have e' : 1-delta (1/4) (1/4) = 3/4 := by linarith
  refine ⟨C,hc,?_,?_⟩
  · simpa only [e',factor,if_false,Bool.false_eq_true,one_mul] using lim false
  · have e'' : factor true (delta (1/4) (1/4)) = 2/5 := by norm_num [factor,e]
    simpa only [e',e''] using lim true

theorem noInverse (h : QuarterLaw) (l : Bool) :
    Tendsto (fun n : ℕ => (n:ℝ)*Gap counter l n) atTop atTop := by
  obtain ⟨C,hc,hu,hl⟩ := h
  have aux : ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (n:ℝ)^((3:ℝ)/4)*Gap counter l n) atTop (𝓝 c) := by
    cases l
    · exact ⟨_,hc,hu⟩
    · exact ⟨_,by exact mul_pos (by norm_num : (0:ℝ)<2/5) hc,hl⟩
  obtain ⟨c,cp,cl⟩ := aux
  have hn := lower (Gap counter l) (3/4) 1 _ (by norm_num) (half_pos cp)
    (((tendsto_order.1 cl).1 _ (half_lt_self cp)).mono fun _ H => H.le)
  simpa only [Real.rpow_one] using hn

theorem fromAnalytic (h : Analytic) :
    NormalLaw ∧ (∀ A : Game, EndPoint A) ∧ Sharp ∧ QuarterLaw := by
  have law : NormalLaw := fun a b ha hn => readout ha (deltaPos _ _) (h a b ha hn)
  exact ⟨law,upperFromLaw law,sharpFromLaw law,fixedFromLaw law⟩
end Two
#print axioms Two.fromAnalytic
#print axioms Two.noInverse
