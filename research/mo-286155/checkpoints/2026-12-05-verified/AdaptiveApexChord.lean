import MirrorInteriorLeg

namespace OMA.S_mo_286155.AdaptiveApex

noncomputable def blend (u v : Point) (t : ℝ) : Point :=
  ((1-t)*u.1+t*v.1,(1-t)*u.2+t*v.2)

/-- The squared radius cannot exceed the larger endpoint radius
along a line segment. -/
theorem chord_upper {u v : Point} {t bound : ℝ} (tLo : 0≤t) (tHi : t≤1)
    (uBound : dot u u≤bound) (vBound : dot v v≤bound) :
    dot (blend u v t) (blend u v t)≤bound := by
  let d : Point := (u.1-v.1,u.2-v.2)
  have split : dot (blend u v t) (blend u v t)=
      (1-t)*dot u u+t*dot v v-t*(1-t)*dot d d := by
    dsimp [dot,blend,d]
    ring
  have nonnegative : 0≤dot d d :=
    add_nonneg (mul_self_nonneg d.1) (mul_self_nonneg d.2)
  have s := sub_nonneg.mpr tHi
  rw [split]
  linarith only [mul_nonneg (mul_nonneg tLo s) nonnegative,
    mul_le_mul_of_nonneg_left uBound s,mul_le_mul_of_nonneg_left vBound tLo]

/-- Two radii of length at least R whose normalized dot product is at
least -e give a chord with a uniform lower bound on squared radius. -/
theorem chord_lower {u v : Point} {a b R e t : ℝ}
    (aLen : dot u u=a*a) (bLen : dot v v=b*b)
    (aMin : R≤a) (bMin : R≤b) (rPos : 0≤R)
    (eLo : 0≤e) (eHi : e≤1)
    (angle : -(e*a*b)≤dot u v)
    (tLo : 0≤t) (tHi : t≤1) :
    (1-e)*R*R/2≤dot (blend u v t) (blend u v t) := by
  let A := (1-t)*a
  let B := t*b
  have after : 0≤1-t := sub_nonneg.mpr tHi
  have xPos : 0≤A := mul_nonneg after (rPos.trans aMin)
  have yPos : 0≤B := mul_nonneg tLo (rPos.trans bMin)
  have total : R≤A+B := by
    dsimp only [A,B]
    nlinarith only [mul_le_mul_of_nonneg_left aMin after,mul_le_mul_of_nonneg_left bMin tLo]
  have totalSq : R*R≤(A+B)*(A+B) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr total) (add_nonneg rPos (add_nonneg xPos yPos))]
  have square : (A+B)*(A+B)≤2*(A*A+B*B) := by nlinarith only [sq_nonneg (A-B)]
  have radius : R*R/2≤A*A+B*B := by linarith only [totalSq,square]
  have relation : dot (blend u v t) (blend u v t)=
      A*A+B*B+2*t*(1-t)*dot u v := by
    calc
      _ = (1-t)*(1-t)*dot u u+t*t*dot v v+2*t*(1-t)*dot u v := by
        dsimp [blend,dot]
        ring
      _ = _ := by rw [aLen,bLen]; dsimp [A,B]; ring
  have nonneg : 0≤2*t*(1-t) := mul_nonneg (mul_nonneg (by norm_num) tLo) after
  have cross : -2*e*A*B≤2*t*(1-t)*dot u v := by
    have le := mul_le_mul_of_nonneg_left angle nonneg
    dsimp [A,B]
    nlinarith only [le]
  have penalty : 0≤e*(A-B)^2 := mul_nonneg eLo (sq_nonneg _)
  have scaledRadius := mul_le_mul_of_nonneg_left radius (sub_nonneg.mpr eHi)
  rw [relation]
  nlinarith only [cross,penalty,scaledRadius]

/-- With the aperture and angle bounds needed by the shallow-left
construction, all points on the chord clear the forced near extent. -/
theorem near_radial_margin {u v : Point} {a b k t : ℝ} (large : 44≤k)
    (aLen : dot u u=a*a) (bLen : dot v v=b*b)
    (aMin : k≤a) (bMin : k≤b) (angle : -(3/k*a*b)≤dot u v)
    (tLo : 0≤t) (tHi : t≤1) :
    (2*k/3+11/24)^2<dot (blend u v t) (blend u v t) := by
  have kPos : 0<k := by linarith only [large]
  have ePos : 0≤(3:ℝ)/k := div_nonneg (by norm_num) kPos.le
  have eSmall : (3:ℝ)/k≤1 := (div_le_iff₀ kPos).mpr (by linarith only [large])
  have body := chord_lower aLen bLen aMin bMin kPos.le ePos eSmall angle tLo tHi
  have formula : (1-3/k)*k*k/2=(k*k-3*k)/2 := by
    field_simp [kPos.ne']
  rw [formula] at body
  have quadratic := mul_nonneg kPos.le (sub_nonneg.mpr large)
  have space : (2*k/3+11/24)^2<(k*k-3*k)/2 := by
    nlinarith only [quadratic,large]
  exact space.trans_le body

/-- A sufficiently steep left support sends this apex approach to the
right faster than the vertical coordinate can change in either direction. -/
theorem outgoing_dominates {m : Mirror} {k a b : ℝ}
    (line : TrapezoidBase.side m (-k) 0) (large : 35≤k)
    (aMin : k-1≤a) (bPos : 0<b) (bMax : b≤k+2) :
    |(reflected m (a,-b)).2|<(reflected m (a,-b)).1 := by
  let w := reflected m (a,-b)
  let impulse := AcuteCapRates.kick (-k) a (-b)
  have form : w=AcuteCapRates.turn (-k) a (-b) :=
    AcuteCapRates.reflection line a (-b)
  have law : impulse*(1+k*k)=2*(k*b-a) := by
    have formula := AcuteCapRates.kick_eq (-k) a (-b)
    change impulse*(1+(-k)*(-k))=2*((-k)*(-b)-a) at formula
    nlinarith only [formula]
  have horizontal : w.1*(1+k*k)=(k*k-1)*a+2*k*b := by
    rw [form]
    change (a+impulse)*(1+k*k)=_
    nlinarith only [law]
  have vertical : w.2*(1+k*k)=(k*k-1)*b-2*k*a := by
    rw [form]
    change (-b-(-k)*impulse)*(1+k*k)=_
    nlinarith only [congrArg (fun z : ℝ => k*z) law]
  have kPos : 0<k := by linarith only [large]
  have denom : 0≤1+k*k := by nlinarith only [sq_nonneg k]
  have growth := mul_nonneg kPos.le (sub_nonneg.mpr large)
  have small : 0<k*k-1-2*k := by nlinarith only [growth,large]
  have big : 0<k*k-1+2*k := by linarith only [small,kPos]
  have sum : 0<(w.1+w.2)*(1+k*k) := by
    have positive := add_pos
      (mul_pos small (show 0<a by linarith only [aMin,large])) (mul_pos big bPos)
    nlinarith only [positive,horizontal,vertical]
  have positiveGap : 0<k*k+2*k+3 := by
    nlinarith only [sq_nonneg k,kPos]
  have difference : 0<(w.1-w.2)*(1+k*k) := by
    have lhs := mul_le_mul_of_nonneg_left aMin big.le
    have rhs := mul_le_mul_of_nonneg_left bMax small.le
    nlinarith only [lhs,rhs,positiveGap,horizontal,vertical]
  have sumPos := pos_of_mul_pos_left sum denom
  have diffPos := pos_of_mul_pos_left difference denom
  exact abs_lt.mpr ⟨by linarith only [sumPos], by linarith only [diffPos]⟩

#print axioms chord_upper
#print axioms near_radial_margin
#print axioms outgoing_dominates

end OMA.S_mo_286155.AdaptiveApex
