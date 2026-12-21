import TwoMain
import WConnect
noncomputable section
namespace Two.Weighted
open Orbit GlobalRM Filter Topology Real
variable {m : ℕ} {a b : ℝ}
lemma onTail (p q : ℕ → Vec) (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (h : Matches p q a b)
    (hn : ∀ᶠ t in atTop, 0 < len (p t) ∧ 0 < len (q t) ∧
      c a*c b < 3*len (p t)*len (q t))
    (hne : ∀ᶠ t in atTop, ¬(mix (p t) true=a ∧ mix (q t) true=b)) :
    ∃ L, 0 < L ∧ Scaled (fun t => len (q t)) (delta a b) L := by
  obtain ⟨n,ht⟩ := eventually_atTop.1 h
  obtain ⟨i,ige,hi⟩ := ((eventually_ge_atTop (n+1)).and (hn.and hne)).exists
  have h0 := ht (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h0
  letI seed : Restart.Seed := ⟨p i,q i,fun j => (h0.1 j).le,fun j => (h0.2.1 j).le⟩
  let A := Restart.normal a b
  have op : Restart.OpenPair a b := by
    refine ⟨ha.1,ha.2,hb.1,hb.2,?_⟩
    change a ≠ mix (p i) true ∨ b ≠ mix (q i) true
    by_contra! z
    exact hi.2 ⟨z.1.symm,z.2.symm⟩
  have nn : Restart.N A a b := ⟨0,hi.1⟩
  have orbit (t : ℕ) : Restart.seedP A t=p (i+t) ∧ Restart.seedQ A t=q (i+t) := by
    induction t with
    | zero => exact ⟨rfl,rfl⟩
    | succ t ih =>
      have e := ht (i+t) (by omega)
      have ep : Restart.seedP A (t+1) = p (i+t+1) := by
        rw [Restart.p_step];unfold A;rw [Restart.formulaD]
        change upd (Restart.seedP A t) (mix (Restart.seedQ A t) true-b)=_
        rw [ih.1,ih.2,e.2.2.1]
      refine ⟨ep,?_⟩
      rw [Restart.q_step];unfold A;rw [Restart.formulaE]
      change upd (Restart.seedQ A t) (a-mix (Restart.seedP A (t+1)) true)=q (i+t+1)
      rw [ih.2,ep,e.2.2.2]
  obtain ⟨_,_,_,L,_,hl,_,hs⟩ := Restart.asymptotic op nn
  refine ⟨L,hl,untranslated (n:=i) ?_⟩
  have eq : Restart.S A = fun j => len (q (i+j)) := by
    funext j;unfold Restart.S;rw [(orbit j).2];rfl
  rw [← eq]
  exact hs

lemma rhoInjective (hm : 0 < m) : Function.Injective (rho m) := by
  intro x y h
  have z := slope m x y
  rw [h,sub_self] at z
  have u : 0 < stretch m := by unfold stretch;positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_left u.ne')

theorem afterM (hm : 0 < m) : AfterMatch m := by
  intro k hk a b d match' _ _
  obtain ⟨e,ha,ha',hb,hl,ht⟩ := bounds hm hk
  have en : entryM m a b := entry hm e hl ht
  have u : (1+(m:ℝ))*a=1 := by unfold a;rw [e];field_simp
  have z : rho m a = 1/2 := by simp [rho,u]
  have h : (0:ℝ) < m := by exact_mod_cast hm
  have q := sqrt_pos.mpr h
  have v : 1 ≤ √(m:ℝ) := by nlinarith [oneM hm,sq_sqrt h.le]
  have p : 0 < rho m b ∧ rho m b < 1 := by
    unfold rho
    have l : (1+(m:ℝ))*b < (1+(m:ℝ))*a :=
      mul_lt_mul_of_pos_left ht (by positivity)
    have c : 0 < (1+(m:ℝ))*b := mul_pos (by positivity) hb
    have w : 0 < 2*√(m:ℝ) := by positivity
    constructor
    · rw [← sub_lt_iff_lt_add',(lt_div_iff₀ w)]
      linarith only [c,v]
    · rw [← lt_sub_iff_add_lt',(div_lt_iff₀ w)]
      linarith only [l,u,v]
  refine onTail _ _ _ _ (by rw [z];norm_num) p match' (rotatedEntry hm en) ?_
  filter_upwards [tailPos hm en] with n hn
  rw [lifts,liftq,rprob hm _ hn.1,rprob hm _ hn.2]
  rintro ⟨x,y⟩
  exact avoid hm e ht n ⟨rhoInjective hm x,rhoInjective hm y⟩

theorem oddColumn (m : ℕ) (hm : 0 < m) : ColumnLaw m :=
  viaMatch hm (approachM hm) (afterM hm)

theorem singleLower (m : ℕ) (hm : 0 < m) : DimensionLower (m+1) :=
  fromColumn m hm (oddColumn m hm)
end Two.Weighted

namespace Two
/-- Both weights on one fixed rational game for each dimension and exponent. -/
theorem allDimensions (n : ℕ) (hn : 3 ≤ n) : DimensionLower n :=
  Weighted.dimensions (fun m hm _ => Weighted.oddColumn m (by omega)) n hn
theorem allNontrivial (n : ℕ) (hn : 2 ≤ n) : DimensionLower n := by
  rw [show n=n-1+1 by omega]
  exact Weighted.singleLower _ (by omega)
end Two
