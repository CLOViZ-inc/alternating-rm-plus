import TwoShape
noncomputable section
namespace Two
open Filter Topology Real Orbit GlobalRM
namespace Far
variable {a b : ℝ}
theorem angleSmall (h : Far a b) : Tendsto (angle a b) atTop (𝓝 0) := by
  let f (t : ℕ) := -bb a b t * (U a b t * V a b t) / 4
  let g (t : ℕ) := aa a b t * (U a b t * V a b t) / 4
  let m (t : ℕ) := 3/2*(mu a*mu b) * (k a b t * u a b t)^2
  have l : Tendsto f atTop (𝓝 0) := by
    have e : Tendsto (fun t => -bb a b t) atTop (𝓝 0) := by
      simpa using ((h.q0.pow 2).const_mul (amp b)).neg
    simpa only [zero_div] using (smallFactor e h.uvb).div_const 4
  have r : Tendsto g atTop (𝓝 0) := by
    have e : Tendsto (aa a b) atTop (𝓝 0) := by
      simpa using ((h.p0.pow 2).const_mul (amp a))
    simpa only [zero_div] using (smallFactor e h.uvb).div_const 4
  have z : Tendsto m atTop (𝓝 0) := by
    simpa using (h.ku0.pow 2).const_mul (3/2*(mu a*mu b))
  have lim := (quadLimit (x:=u a b) (y:=v a b) l r (tendsto_const_nhds (x:=(0:ℝ)))
    (h.valid.mono fun _ t => t.2.2.2.2.1)).add z
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [h.valid] with t ht
  have hd := ht.2.2.2.2.1
  change 0 < u a b t^2 + v a b t^2 at hd
  dsimp only [m,g,f,angle,radius2,angularPoly,aa,bb,cc]
  rw [← ht.2.2.2.2.2.1,← ht.2.2.2.2.2.2,k]
  field_simp;ring
end Far
end Two
