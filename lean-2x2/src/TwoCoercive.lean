import TwoBounded
noncomputable section
namespace Two
open Filter Topology GlobalRM Orbit Real
def hcoeff (a x : ℝ) :=
  c a / (radial x * (radial a * radial x + (a*x+(1-a)*(1-x))))
lemma cRad (a : ℝ) : c a = radial a * AltRM.f a := by
  unfold c
  rw [show AltRM.f a^3 = AltRM.f a * AltRM.f a^2 by ring,
    Real.sqrt_mul (fpos a).le,Real.sqrt_sq (fpos a).le]
  rfl

lemma hcoeffLimit {f : ℕ → ℝ} {a : ℝ} (ha : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun n => hcoeff a (f n)) atTop (𝓝 (1/2)) := by
  have h := radLim ha
  have e := h.mul ((h.const_mul (radial a)).add
    ((ha.const_mul a).add (((tendsto_const_nhds (x:=(1:ℝ))).sub ha).const_mul (1-a))))
  have eq : radial a * (radial a * radial a + (a*a+(1-a)*(1-a))) = 2*c a := by
    rw [cRad,← sq, radsq,AltRM.f];ring
  rw [eq] at e
  have he := (tendsto_const_nhds (x:=c a)).div e (mul_pos (by norm_num) (cpos _)).ne'
  rw [show c a / (2*c a) = 1/2 by have hc := cpos a;field_simp;ring] at he
  exact he

lemma hcoeffEq (P : Vec) (a : ℝ) (hp : ∀ i, 0 ≤ P i) (hr : 0 < len P)
    (ha : 0 < a ∧ a < 1) :
    loss a P = hcoeff a (mix P true) * ((mix P true-a)/√(c a/len P))^2 := by
  let x := mix P true
  let m := P true + P false
  have hm : 0 < m := hr.trans_le (len_le _ hp)
  have hc := cpos a
  have eq : len P = m*radial x := radialEq P hp
  have hex : radial a*len P+projection a P = m*(radial a*radial x+(a*x+(1-a)*(1-x))) := by
    rw [eq,projection]
    have ht : P true = m*x := (decomp P hp).1
    have hf : P false = m*(1-x) := (decomp P hp).2
    rw [ht,hf];ring
  have he := determinant a P hp
  rw [hex] at he
  have hx := radpos x
  have hder : 0 < radial a * radial x + (a*x+(1-a)*(1-x)) := by
    apply pos_of_mul_pos_right _ hm.le
    rw [← hex]
    exact add_pos_of_pos_of_nonneg (mul_pos (radpos _) hr) (projNN a _ ha hp)
  change loss a P = hcoeff a x * ((x-a)/√(c a/len P))^2
  rw [div_pow,Real.sq_sqrt (div_pos hc hr).le,eq,hcoeff]
  change loss a P * (m * (radial a * radial x + (a*x+(1-a)*(1-x)))) = m^2*(x-a)^2 at he
  apply mul_left_cancel₀ hm.ne'
  field_simp
  linear_combination (radial x*c a) * he

def polyA (k m n : ℝ) := (k*m/2+n/2)/(3-k^2)
def polyG (k m n : ℝ) := -(-k*n+m/2+k*n/2)/(3-k^2)
def polyE (k m n : ℝ) := (m/2+3*k*polyA k m n+3*polyG k m n)/2
def polyF (k m n : ℝ) := (3*polyA k m n+3*k*polyG k m n-n/2)/2
def bx (k m n x y : ℝ) := k*(polyA k m n*x+polyE k m n*y)
def byc (k m n x y : ℝ) := k*(polyF k m n*x+polyG k m n*y)
lemma polyRewrite (k m n x y : ℝ) : poly k m n x y = bx k m n x y*x^2+byc k m n x y*y^2 := by
  change k*AltRM.cubic (polyA k m n) (polyE k m n) (polyF k m n) (polyG k m n) x y = _
  unfold AltRM.cubic bx byc
  ring

lemma polyLimit {f g h x y : ℕ → ℝ} {k m n : ℝ} (hk : k^2 < 3)
    (a : Tendsto f atTop (𝓝 k)) (b : Tendsto g atTop (𝓝 m)) (c : Tendsto h atTop (𝓝 n))
    (d : Tendsto x atTop (𝓝 0)) (e : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun t => bx (f t) (g t) (h t) (x t) (y t)) atTop (𝓝 0) ∧
    Tendsto (fun t => byc (f t) (g t) (h t) (x t) (y t)) atTop (𝓝 0) := by
  have den := (tendsto_const_nhds (x:=(3:ℝ))).sub (a.pow 2)
  have nn := (sub_pos.mpr hk).ne'
  have hA := (((a.mul b).div_const 2).add (c.div_const 2)).div den nn
  have hG := ((((a.neg.mul c).add (b.div_const 2)).add ((a.mul c).div_const 2)).neg).div den nn
  have hE := (((b.div_const 2).add ((a.const_mul 3).mul hA)).add (hG.const_mul 3)).div_const 2
  have hF := (((hA.const_mul 3).add ((a.const_mul 3).mul hG)).sub (c.div_const 2)).div_const 2
  have hx := a.mul ((hA.mul d).add (hE.mul e))
  have hy := a.mul ((hF.mul d).add (hG.mul e))
  simp only [mul_zero,add_zero] at hx hy
  exact ⟨hx,hy⟩

def jx (a b : ℝ) (t : ℕ) := hcoeff a (X (normal a b) t) +
  bx (k a b t) (mu a*p a b t) (mu b*q a b t) (u a b t) (v a b t)
def jy (a b : ℝ) (t : ℕ) := hcoeff b (Y (normal a b) t) +
  byc (k a b t) (mu a*p a b t) (mu b*q a b t) (u a b t) (v a b t)

theorem jExact {a b : ℝ} (ho : OpenPair a b) (t : ℕ) (hr : 0 < R (normal a b) t)
    (hs : 0 < S (normal a b) t) : J a b t =
    jx a b t*u a b t^2 + jy a b t*v a b t^2 + k a b t*u a b t*v a b t/2 := by
  have hx : loss a (P (normal a b) t) = hcoeff a (X (normal a b) t)*u a b t^2 :=
    hcoeffEq _ _ (posP _ _) hr ⟨ho.1,ho.2.1⟩
  have hy : loss b (Q (normal a b) t) = hcoeff b (Y (normal a b) t)*v a b t^2 :=
    hcoeffEq _ _ (posQ _ _) hs ⟨ho.2.2.1,ho.2.2.2.1⟩
  have pp : 0 < p a b t := sqrt_pos.mpr (div_pos (cpos _) hr)
  have qp : 0 < q a b t := sqrt_pos.mpr (div_pos (cpos _) hs)
  have he : k a b t*u a b t*v a b t = U a b t*V a b t := by
    rw [k,u,v];field_simp;ring
  rw [J,H,hx,hy,he,B,polyRewrite,jx,jy]
  ring
end Two
