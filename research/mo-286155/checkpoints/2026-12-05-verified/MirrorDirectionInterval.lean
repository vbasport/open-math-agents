import MirrorPolynomialRayCheck

namespace OMA.S_mo_286155.ReflectingPolynomialCertificate.DirectionInterval

open ObtuseLowerGapMap MirrorEndpointEvents MirrorTipConventions MirrorWordAvoidance
open SourceBox (BoxRay Corner Parameter blend lin mix pointAt quad rayAt valid)

/-- The source stays fixed while the first interpolation coordinate varies the launch slope. -/
def launch (ox oy h lo hi : ℚ) : BoxRay := fun i =>
  let s := match i with | .sw | .nw => lo | .se | .ne => hi
  let dy := h*s
  ⟨⟨(Linear.const ox).quad,(Linear.const oy).quad,.const 1⟩,
    (.const h,.const dy),(Linear.const (ox*dy-oy*h)).quad⟩

theorem launch_origin (p : Parameter) (ox oy h lo hi : ℚ) :
    (rayAt p (launch ox oy h lo hi)).origin=((ox:ℝ),(oy:ℝ)) := by
  apply Prod.ext <;>
    simp [rayAt,pointAt,lin,quad,blend,mix,launch,Linear.const,Linear.at,Linear.quad,Quadratic.at] <;> ring

theorem launch_direction (p : Parameter) (ox oy h lo hi : ℚ) :
    (rayAt p (launch ox oy h lo hi)).direction=((h:ℝ),(h:ℝ)*mix p.x lo hi) := by
  apply Prod.ext <;>
    simp [rayAt,lin,blend,mix,launch,Linear.const,Linear.at] <;> ring

theorem launch_valid (p : Parameter) (ox oy h lo hi : ℚ) :
    valid p (launch ox oy h lo hi) := by
  refine ⟨?_,?_⟩
  · have den : lin p (fun i => (launch ox oy h lo hi i).origin.den)=1 := by
      simp [lin,blend,mix,launch,Linear.const,Linear.at]
    rw [den]
    norm_num
  · rw [launch_origin,launch_direction]
    simp [quad,blend,mix,launch,Linear.const,Linear.quad,Quadratic.at,angular,moment]
    ring

/-- The checker can certify an entire interval of launch slopes from a fixed source. -/
theorem escapes_on_Icc {n m : ℕ} {ms : Fin n → Mirror} {index : Fin m → Fin n}
    {ranges : Fin m → ContactRange} {ox oy h lo hi : ℚ} {u : ℝ} {budget : ℕ}
    (uPos : 0<u) (uLe : u≤1) (width : (lo:ℝ)<hi)
    (covers : Function.Surjective index) (fits : ∀ i, (ranges i).Fits u (ms (index i)))
    (checked : SourceBox.check ranges budget (launch ox oy h lo hi)=true)
    (s : ℝ) (lower : (lo:ℝ)≤s) (upper : s≤hi) :
    EscapesWithReflectingTips ms ⟨(ox,oy),(h,(h:ℝ)*s)⟩ := by
  let w := (s-(lo:ℝ))/((hi:ℝ)-(lo:ℝ))
  have denom : 0<(hi:ℝ)-(lo:ℝ) := sub_pos.mpr width
  let p : Parameter := ⟨u,w,0,uPos,uLe,
    ⟨div_nonneg (sub_nonneg.mpr lower) denom.le,
     (div_le_one denom).mpr (sub_le_sub_right upper _)⟩,by constructor <;> norm_num⟩
  have xEq : mix p.x lo hi=s := by
    have multiply : w*((hi:ℝ)-(lo:ℝ))=s-(lo:ℝ) := div_mul_cancel₀ _ denom.ne'
    change mix w lo hi=s
    unfold mix
    linarith only [multiply]
  have at_p := SourceBox.check_sound p covers fits (launch_valid p ox oy h lo hi) checked
  have rayEq : rayAt p (launch ox oy h lo hi)=⟨(ox,oy),(h,(h:ℝ)*s)⟩ := by
    have origin := launch_origin p ox oy h lo hi
    have direction := launch_direction p ox oy h lo hi
    rw [xEq] at direction
    cases e : rayAt p (launch ox oy h lo hi) with
    | mk o v =>
      exact congrArg₂ Ray.mk (by simpa [e] using origin) (by simpa [e] using direction)
  rwa [rayEq] at at_p

/-- Any smaller open subinterval contains a launch avoiding arbitrary
finite lists of slopes and escaping with either endpoint convention. -/
theorem escapes_avoiding_lists {n m : ℕ} {ms : Fin n → Mirror} {index : Fin m → Fin n}
    {ranges : Fin m → ContactRange} {ox oy h lo hi : ℚ} {u a b : ℝ} {budget : ℕ}
    (axis : (h:ℝ)≠0) (uPos : 0<u) (uLe : u≤1)
    (lower : (lo:ℝ)≤a) (width : a<b) (upper : b≤(hi:ℝ))
    (covers : Function.Surjective index) (fits : ∀ i, (ranges i).Fits u (ms (index i)))
    (checked : SourceBox.check ranges budget (launch ox oy h lo hi)=true) (cuts : ℕ → List ℝ) :
    ∃ s, a<s ∧ s<b ∧ (∀ k, s∉cuts k) ∧
      EscapesWithReflectingTips ms ⟨(ox,oy),(h,(h:ℝ)*s)⟩ ∧ Escapes ms ⟨(ox,oy),(h,(h:ℝ)*s)⟩ := by
  obtain ⟨s,sa,sb,avoids⟩ := avoid_finite_lists (fun k => cuts k ++ endpointSlopes ms (ox,oy) k) a b width
  have tips := escapes_on_Icc uPos uLe (lower.trans_lt (width.trans_le upper)) covers fits checked s
    (lower.trans sa.le) (sb.le.trans upper)
  have interior := (escapes_agree axis
    (fun k h => avoids k (List.mem_append_right _ h))).mp tips
  exact ⟨s,sa,sb,fun k h => avoids k (List.mem_append_left _ h),tips,interior⟩

#print axioms escapes_on_Icc
#print axioms escapes_avoiding_lists

end OMA.S_mo_286155.ReflectingPolynomialCertificate.DirectionInterval
