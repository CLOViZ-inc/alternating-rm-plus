import TwoExit
noncomputable section
namespace Two
open Orbit Filter Topology GlobalRM
namespace Weighted

def center (m : ℕ) : ℚ := 1/(1+m:ℚ)
def off (m k : ℕ) : ℚ := center m * (1-1/(k:ℚ))
def speed (m k : ℕ) : ℝ := 1/(7/2+1/((m:ℝ)*(k:ℝ)^2))

lemma rates (m k : ℕ) (hm : 0 < m) (hk : 4 < k) :
    0 < speed m k ∧ 1-speed m k ≤ beta (1/2) (1/2-1/k) := by
  have p : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have v : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have u : (0:ℝ) < m := by linarith
  unfold beta speed
  refine ⟨by positivity,sub_le_sub_left (one_div_le_one_div_of_le (by positivity) ?_) _⟩
  rw [sub_self,sub_right_comm,sub_self]
  have a := one_div_le_one_div_of_le (sq_pos_of_pos v)
    (le_mul_of_one_le_left (sq_nonneg (k:ℝ)) p)
  rw [zero_sub,neg_sq,div_pow,one_pow]
  linarith only [a,one_div_pos.mpr (sq_pos_of_pos v)]

lemma bounds {m k : ℕ} (hm : 0 < m) (hk : 4 < k) :
    ((center m:ℝ) = 1/(1+m:ℝ)) ∧ 0 < (center m:ℝ) ∧ (center m:ℝ) < 1 ∧
    0 < (off m k:ℝ) ∧ 3/4*(center m:ℝ) ≤ (off m k:ℝ) ∧ (off m k:ℝ) < (center m:ℝ) := by
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  have e : (center m:ℝ) = 1/(1+m:ℝ) := by simp [center]
  have f : (off m k:ℝ) = (center m:ℝ)*(1-1/(k:ℝ)) := by simp [off]
  have u : (4:ℝ) < k := by exact_mod_cast hk
  have q := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 4) u
  have y := one_div_pos.mpr (by linarith : (0:ℝ) < k)
  have a : 0 < (center m:ℝ) := by rw [e];positivity
  refine ⟨e,a,?_,?_,?_,?_⟩
  · rw [e];exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  · rw [f];exact mul_pos a (by linarith)
  · rw [f,mul_comm];exact mul_le_mul_of_nonneg_left (by linarith) a.le
  · rw [f];exact mul_lt_of_lt_one_right a (by linarith)

def ColumnLaw (m : ℕ) : Prop :=
  ∀ k : ℕ, 4 < k → entryM m (center m) (off m k) →
    Attained m (center m) (off m k) (speed m k)

theorem fromColumn (m : ℕ) (hm : 0 < m) (law : ColumnLaw m) : DimensionLower (m+1) := by
  apply weightedReduction m hm
  intro ε hε
  obtain ⟨k,hk,_,_,hd⟩ := rational_family ε hε
  obtain ⟨e,ha,ha',hb,hl,ht⟩ := bounds hm hk
  obtain ⟨p,q⟩ := rates m k hm hk
  have h := law k hk (entry hm e hl ht)
  refine ⟨center m,off m k,by exact_mod_cast ha,by exact_mod_cast ha',by exact_mod_cast hb,
    by exact_mod_cast (ht.trans ha'),?_⟩
  exact lowerMean hm ⟨ha,ha'⟩ hb (ht.trans_eq e) p h (q.trans_lt hd)

theorem dimensions (h : ∀ m : ℕ, 2 ≤ m → Even m → ColumnLaw m) (n : ℕ) (hn : 3 ≤ n) :
    DimensionLower n := by
  rcases Nat.even_or_odd n with ⟨m,e⟩|⟨m,e⟩
  · rw [show n = 2*m by omega];exact evenLower m (by omega)
  · rw [e];exact fromColumn (2*m) (by omega) (h _ (by omega) ⟨m,by omega⟩)
end Weighted
end Two
#print axioms Two.Weighted.fromColumn
#print axioms Two.Weighted.dimensions
