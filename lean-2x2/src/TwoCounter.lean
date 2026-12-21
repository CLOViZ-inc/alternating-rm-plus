import TwoUniform
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology Finset
lemma forceHalf {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    {C : ℝ} (hg : ∀ᶠ (n : ℕ) in atTop, (n:ℝ)*Gap (normal a b) false n ≤ C) :
    a = 1/2 ∧ b = 1/2 := by
  let A := normal a b
  obtain ⟨⟨K,hk⟩,⟨B,hb⟩⟩ := prefixBound ho hg
  obtain ⟨hr,hs,_⟩ := growth ho hn
  have hx : Tendsto (X A) atTop (𝓝 (1/2)) := by
    apply readHalf (P A) (V a b) (partialSum (V a b)) (posP A) (fun _ => rfl) _ _ hb hr
    · intro t
      unfold A;rw [p_step,formulaD];rfl
    · intro t;exact sum_range_succ _ _
  let z (t : ℕ) := -partialSum (U a b) t - X A t
  have hz (t : ℕ) : |z t| ≤ K+1 := by
    have hx' : 0 ≤ X A t ∧ X A t ≤ 1 := in01 (stateX A t)
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_neg];exact hk t)
      (by rw [abs_of_nonneg hx'.1];exact hx'.2))
  have hy : Tendsto (Y A) atTop (𝓝 (1/2)) := by
    apply readHalf (Q A) (fun t => -U a b (t+1)) z (posQ A) (fun _ => rfl) _ _ hz hs
    · intro t
      unfold A;rw [q_step,formulaE,← neg_sub];rfl
    · intro t
      simp only [z,partialSum,sum_range_succ,U,A];ring
  exact ⟨center hk hx,center hb hy⟩

theorem uniformLower {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    (C : ℝ) (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ C < (n:ℝ)*Gap (normal a b) false n := by
  by_contra! h
  obtain ⟨ha,hb⟩ := forceHalf ho hn (C:=C) (eventually_atTop.2 ⟨m,h⟩)
  exact ho.2.2.2.2.elim (fun h => h ha) (fun h => h hb)

theorem uniformNoBound {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b) :
    ¬ PowerBound (Gap (normal a b) false) 1 := by
  rintro ⟨C,h⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  obtain ⟨n,l,r⟩ := uniformLower ho hn C m
  exact not_lt_of_ge (by simpa only [rpow_one] using (hm n l).2) r

/-- A fixed rational matrix, not a sequence of games depending on the horizon. -/
theorem fixedUniform (C : ℝ) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ C < (n:ℝ)*Gap counter false n :=
  uniformLower (a:=1/4) (b:=1/4) (by norm_num [OpenPair]) counterN C m

theorem fixedNoBound : ¬ PowerBound (Gap counter false) 1 :=
  uniformNoBound (a:=1/4) (b:=1/4) (by norm_num [OpenPair]) counterN

theorem familyUniform (k : ℕ) (hk : 4 < k) (C : ℝ) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ C < (n:ℝ)*Gap (witness k) false n :=
  uniformLower (witnessOpen k hk) (witnessN k hk) C m
end Two
#print axioms Two.fixedUniform
#print axioms Two.fixedNoBound
#print axioms Two.familyUniform
