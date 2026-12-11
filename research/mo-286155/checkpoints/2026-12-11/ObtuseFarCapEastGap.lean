import ObtuseFiniteAngularSurvival
import ObtuseNearDirectRightPair
import CapSliceDiagnostics

namespace OMA.S_mo_286155.ObtuseFarCapEastGap

open TrapezoidBase MirrorInteriorLeg MirrorTipConventions MirrorWordUnfold MirrorEndpointEvents
open ObtuseDirectTipAim ObtuseNearDirectRightPair
open ObtuseReturnBranchDomain ObtuseFiniteAngularSurvival

private theorem far_east_first_contact_data {ms : Fin 4 → Mirror} {p q H K x u ε t : ℝ} {i : Fin 4}
    (geo : Layout ms p q H K) (xLeft : p*K≤x) (uEast : -p<u)
    (rate : 0<q+u) (nearBelow : H≤K-ε) (fast : (q-p)*K<(q+u)*ε)
    (nearEast : ∀ z∈(ms 2).closedSegment, z.1≤q*H)
    (hit : ClosedContact ⟨(x,K),(u,-1)⟩ (ms i) t) :
    i=1 ∧ (q+u)*t=q*K-x ∧ t<ε := by
  rcases index_values i with rfl | rfl | rfl | rfl
  · have line := sub_eq_zero.mp (side_at_closed_point geo.left hit.2.1)
    change x+t*u=p*(K+t*(-1)) at line
    have moves := mul_pos hit.1 (show 0<u+p by linarith only [uEast])
    nlinarith only [line,xLeft,moves]
  · have line := sub_eq_zero.mp (side_at_closed_point geo.right hit.2.1)
    change x+t*u=q*(K+t*(-1)) at line
    have clock : (q+u)*t=q*K-x := by nlinarith only [line]
    have below : (q+u)*t<(q+u)*ε := by nlinarith only [clock,xLeft,fast]
    exact ⟨rfl,clock,lt_of_mul_lt_mul_left below rate.le⟩
  · have level := level_at_closed_point geo.near hit.2.1
    have within := nearEast _ hit.2.1
    change K+t*(-1)=H at level
    change x+t*u≤q*H at within
    have later : ε≤t := by linarith only [level,nearBelow]
    have progress := mul_le_mul_of_nonneg_left later rate.le
    nlinarith only [within,xLeft,fast,progress,show q*H=q*(K-t) by rw [←level]; ring]
  · have level := level_at_closed_point geo.far hit.2.1
    change K+t*(-1)=K at level
    linarith only [level,hit.1]

private theorem rising_right_departure_is_clear {ms : Fin 4 → Mirror} {p q H K s W : ℝ}
    {z : Point} (geo : Layout ms p q H K) (separated : p<q) (Wpos : 0<W)
    (sLeft : p≤s) (sRight : s<q) (onRight : z∈(ms 1).closedSegment)
    (aboveNear : H<z.2) (high : 0<z.2)
    (eastOfFar : max (ms 3).startPoint.1 (ms 3).endPoint.1<q*z.2+s*(K-z.2)) :
    ∀ i t, ¬ClosedContact ⟨z,(s*W,W)⟩ (ms i) t := by
  intro i t hit
  have xOn := sub_eq_zero.mp (side_at_closed_point geo.right onRight)
  have rises : 0<t*W := mul_pos hit.1 Wpos
  rcases index_values i with rfl | rfl | rfl | rfl
  · have line := sub_eq_zero.mp (side_at_closed_point geo.left hit.2.1)
    change z.1+t*(s*W)=p*(z.2+t*W) at line
    nlinarith only [line,xOn,mul_pos (sub_pos.mpr separated) high,
      mul_nonneg (sub_nonneg.mpr sLeft) rises.le]
  · have line := sub_eq_zero.mp (side_at_closed_point geo.right hit.2.1)
    change z.1+t*(s*W)=q*(z.2+t*W) at line
    nlinarith only [line,xOn,mul_pos (sub_pos.mpr sRight) rises]
  · have level := level_at_closed_point geo.near hit.2.1
    change z.2+t*W=H at level
    linarith only [level,rises,aboveNear]
  · have level := level_at_closed_point geo.far hit.2.1
    change z.2+t*W=K at level
    have landing : advance z (s*W,W) t=(q*z.2+s*(K-z.2),K) := by
      apply Prod.ext
      · change z.1+t*(s*W)=q*z.2+s*(K-z.2)
        linear_combination xOn+s*level
      · exact level
    have member : (q*z.2+s*(K-z.2),K)∈(ms 3).closedSegment := landing ▸ hit.2.1
    exact eastOfFar.not_ge ((ObtuseCornerReduction.horizontal_closed geo.far _).mp member).2

/-- For a sufficiently eastward far-cap launch the only possible first
hit is on the right tilt close to the far level. Either the right tilt
is absent there or the rebound passes east of the far segment. -/
theorem far_east_departure_at_most_one_reflection {ms : Fin 4 → Mirror}
    {p q H K x u ε : ℝ} (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q)
    (wide : 1+p*q≤0) (lower : 0≤H)
    (xLeft : p*K≤x) (uEast : -p<u) (nearBelow : H≤K-ε) (fast : (q-p)*K<(q+u)*ε)
    (nearEast : ∀ z∈(ms 2).closedSegment, z.1≤q*H)
    (rightClear : ∀ z∈(ms 1).closedSegment, K-ε<z.2 → z.2≤K →
      max (ms 3).startPoint.1 (ms 3).endPoint.1<q*K-(q-p)*ε) :
    EscapesWithReflectingTips ms ⟨(x,K),(u,-1)⟩ ∧
      ∀ w b, Follows ms w ⟨(x,K),(u,-1)⟩ b → w.length≤1 := by
  let start : Ray := ⟨(x,K),(u,-1)⟩
  have uPos := (neg_pos.mpr pNeg).trans uEast
  have rate : 0<q+u := add_pos qPos uPos
  have moving : start.direction≠(0,0) := by
    intro still
    have vertical := congrArg Prod.snd still
    norm_num [start] at vertical
  have data {i t} (hit : ClosedContact start (ms i) t) :=
    far_east_first_contact_data geo xLeft uEast rate nearBelow fast nearEast hit
  have clearAfter {i t} (hit : ClosedContact start (ms i) t) :
      ∀ j s, ¬ClosedContact (afterHit start (ms i) t) (ms j) s := by
    obtain ⟨rfl,_,close⟩ := data hit
    let z := advance start.origin start.direction t
    have height : z.2=K-t := by simp [z,start,advance,sub_eq_add_neg]
    have high : K-ε<z.2 := by linarith only [height,close]
    have belowFar : z.2≤K := by linarith only [height,hit.1]
    have pastNear := nearBelow.trans_lt high
    have clears := rightClear z hit.2.1 high belowFar
    obtain ⟨leftRate,rightRate,W,Wpos,turn⟩ := right_descent_rebound_kinematics pNeg qPos wide
      one_pos uEast.le geo.right
    simp only [mul_one] at turn
    have pastFar : max (ms 3).startPoint.1 (ms 3).endPoint.1<
        q*z.2+right_descent_rebound_ratio q u*(K-z.2) := by
      let s := right_descent_rebound_ratio q u
      change max (ms 3).startPoint.1 (ms 3).endPoint.1<q*z.2+s*(K-z.2)
      have timeBound : K-z.2≤ε := by linarith only [high]
      have epsNonneg : 0≤ε := (sub_nonneg.mpr belowFar).trans timeBound
      have gap1 : (q-s)*(K-z.2)≤(q-s)*ε :=
        mul_le_mul_of_nonneg_left timeBound (sub_nonneg.mpr rightRate.le)
      have sLow : p≤s := leftRate
      have gap2 : (q-s)*ε≤(q-p)*ε :=
        mul_le_mul_of_nonneg_right (by linarith only [sLow]) epsNonneg
      nlinarith only [clears,gap1,gap2]
    change ∀ j s, ¬ClosedContact ⟨z,reflected (ms 1) (u,-1)⟩ (ms j) s
    rw [turn]
    exact rising_right_departure_is_clear geo (pNeg.trans qPos) Wpos leftRate rightRate
      hit.2.1 pastNear (lower.trans_lt pastNear) pastFar
  constructor
  · by_cases someContact : ∃ i t, ClosedContact start (ms i) t
    · obtain ⟨i,t,hit⟩ := someContact
      have first : ClosedFirst ms start i t := ⟨hit,fun j s earlier other => by
        have eq₁ := (data hit).2.1
        have eq₂ := (data other).2.1
        nlinarith only [eq₁,eq₂,mul_pos rate (sub_pos.mpr earlier)]⟩
      have outgoing : (afterHit start (ms i) t).direction≠(0,0) := by
        change reflected (ms i) start.direction≠(0,0)
        intro still
        apply moving
        rw [←mirror_involution (ms i) start.direction,still]
        simp [reflected,dot]
      exact ⟨[i],_,.hit first (.nil _),outgoing,clearAfter hit⟩
    · exact ⟨[],_,.nil _,moving,fun i t hit => someContact ⟨i,t,hit⟩⟩
  · intro w b route
    cases route with
    | nil => simp
    | hit first tail =>
      cases tail with
      | nil => simp
      | hit second _ =>
        exact (clearAfter (closed_contact_of_hit first.1) _ _ (closed_contact_of_hit second.1)).elim

#print axioms far_east_departure_at_most_one_reflection

private theorem choose_height_margin {H K c d : ℝ} (levels : H<K) (cPos : 0<c) (dPos : 0<d) :
    ∃ ε>0, H≤K-ε ∧ c*ε<d := by
  let ε := min ((K-H)/2) (d/(2*c))
  have positive : 0<ε := lt_min (half_pos (sub_pos.mpr levels)) (div_pos dPos (by positivity))
  have high : ε≤(K-H)/2 := min_le_left _ _
  have small : c*ε≤d/2 := by
    have bound := (le_div_iff₀ (show 0<2*c by positivity)).mp (min_le_right ((K-H)/2) (d/(2*c)))
    nlinarith only [bound]
  exact ⟨ε,positive,by linarith only [levels,high],small.trans_lt (by linarith only [dPos])⟩

/-- The far horizontal mirror has an entire tail of escaping downward
slopes when both caps lie within the indicated obtuse wedge. This includes the case when the
far mirror reaches the right support and the tilt leaves the gap. -/
theorem far_cap_eventually_escapes_east {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) (lower : 0≤H)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearEast : ∀ z∈(ms 2).closedSegment, z.1≤q*H)
    (farInside : ∀ z∈(ms 3).closedSegment, p*K≤z.1 ∧ z.1≤q*K) :
    ∃ U : ℝ, ∀ u>U, ∀ z∈(ms 3).closedSegment,
      EscapesWithReflectingTips ms ⟨z,(u,-1)⟩ ∧
      ∀ w b, Follows ms w ⟨z,(u,-1)⟩ b → w.length≤1 := by
  have wedge := sub_pos.mpr (pNeg.trans qPos)
  let east := max (ms 3).startPoint.1 (ms 3).endPoint.1
  have onEast : (east,K)∈(ms 3).closedSegment :=
    (ObtuseCornerReduction.horizontal_closed geo.far east).mpr
      ⟨(min_le_left _ _).trans (le_max_left _ _),le_rfl⟩
  have bound : east≤q*K := (farInside _ onEast).2
  have close : ∃ ε>0, H≤K-ε ∧ ∀ z∈(ms 1).closedSegment, K-ε<z.2 → z.2≤K →
      east<q*K-(q-p)*ε := by
    rcases bound.lt_or_eq with inset | corner
    · obtain ⟨ε,pos,above,small⟩ := choose_height_margin geo.heights wedge (sub_pos.mpr inset)
      exact ⟨ε,pos,above,fun _ _ _ _ => by linarith only [small]⟩
    · obtain ⟨d,dPos,apartGap⟩ := MirrorSeparation.finite_gap_of_disjoint ms apart
      obtain ⟨ε,pos,above,small⟩ := choose_height_margin geo.heights
        (show 0<q+1 by linarith only [qPos]) dPos
      refine ⟨ε,pos,above,?_⟩
      intro z onRight high below
      have xOn := sub_eq_zero.mp (side_at_closed_point geo.right onRight)
      have distance := apartGap 3 1 (by decide) _ onEast z onRight
      change d≤|east-z.1|+|K-z.2| at distance
      rw [corner,xOn] at distance
      rw [abs_of_nonneg (by nlinarith only [mul_nonneg qPos.le (sub_nonneg.mpr below)]),
        abs_of_nonneg (sub_nonneg.mpr below)] at distance
      have closer := mul_lt_mul_of_pos_left (show K-z.2<ε by linarith only [high])
        (show 0<q+1 by linarith only [qPos])
      exfalso
      nlinarith only [small,distance,closer]
  obtain ⟨ε,pos,above,clear⟩ := close
  let U := max (-p) ((q-p)*K/ε)
  refine ⟨U,?_⟩
  intro u large z onFar
  have height := level_at_closed_point geo.far onFar
  have xLeft := (farInside z onFar).1
  have uEast : -p<u := (le_max_left _ _).trans_lt large
  have bigger : (q-p)*K<u*ε := (div_lt_iff₀ pos).mp ((le_max_right _ _).trans_lt large)
  have fast : (q-p)*K<(q+u)*ε := by nlinarith only [bigger,mul_pos qPos pos]
  have shape : (z.1,K)=z := Prod.ext rfl height.symm
  rw [←shape]
  exact far_east_departure_at_most_one_reflection geo pNeg qPos wide lower xLeft uEast above fast nearEast clear

/-- The uniform two-reflection exclusion remains valid after closing
the angular survival projection. -/
theorem far_cap_east_angular_gap {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (wide : 1+p*q≤0) (lower : 0≤H)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (nearEast : ∀ z∈(ms 2).closedSegment, z.1≤q*H)
    (farInside : ∀ z∈(ms 3).closedSegment, p*K≤z.1 ∧ z.1≤q*K) :
    ∃ U : ℝ, ∀ u>U, u∉closure (downwardPrefixSlopes ms (ms 3) K 2) := by
  obtain ⟨U,all⟩ := far_cap_eventually_escapes_east geo pNeg qPos wide lower apart nearEast farInside
  refine ⟨U,?_⟩
  have empty : Set.Ioi U ∩ downwardPrefixSlopes ms (ms 3) K 2 ⊆ (∅ : Set ℝ) := by
    rintro v ⟨large,J,onFar,w,b,length,path⟩
    have limit := (all v large _ onFar).2 w b path
    omega
  intro u large member
  exact closure_minimal empty isClosed_empty (isOpen_Ioi.inter_closure ⟨large,member⟩)

#print axioms far_cap_eventually_escapes_east
#print axioms far_cap_east_angular_gap

private noncomputable def diagnosticMirrors (i : Fin 4) : Mirror :=
  (CapSliceDiagnostics.layout i).real

private theorem diagnostic_layout : Layout diagnosticMirrors (-9) 8 1 7 := by
  constructor <;> norm_num [side,base,diagnosticMirrors,CapSliceDiagnostics.layout,
    ObtuseRationalEscapeChecks.QMirror.real,ReflectingBranchCertificate.point]

private theorem diagnostic_near_east (z : Point) (member : z∈(diagnosticMirrors 2).closedSegment) :
    z.1≤8*(1:ℝ) := by
  have shape : (z.1,1)=z := Prod.ext rfl (level_at_closed_point diagnostic_layout.near member).symm
  have bounds := (ObtuseCornerReduction.horizontal_closed diagnostic_layout.near z.1).mp (shape.symm ▸ member)
  norm_num [diagnosticMirrors,CapSliceDiagnostics.layout,ObtuseRationalEscapeChecks.QMirror.real,
    ReflectingBranchCertificate.point] at bounds
  linarith only [bounds.2]

/-- In the near-closed layout, the full far horizontal segment has
a certified open interval of slopes with no two-reflection path. -/
theorem diagnostic_far_east_gap {u : ℝ} (large : 300000<u) :
    u∉closure (downwardPrefixSlopes diagnosticMirrors (diagnosticMirrors 3) 7 2) := by
  have fails : Set.Ioi (300000:ℝ) ∩ downwardPrefixSlopes diagnosticMirrors
      (diagnosticMirrors 3) 7 2 ⊆ (∅ : Set ℝ) := by
    rintro v ⟨fastV,J,onFar,w,b,length,path⟩
    change (300000:ℝ)<v at fastV
    have bounds := (ObtuseCornerReduction.horizontal_closed diagnostic_layout.far (J-7*v)).mp onFar
    norm_num [diagnosticMirrors,CapSliceDiagnostics.layout,ObtuseRationalEscapeChecks.QMirror.real,
      ReflectingBranchCertificate.point] at bounds
    have noSecond := far_east_departure_at_most_one_reflection (ε:=1/2000)
      diagnostic_layout (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show (-9:ℝ)*7≤J-7*v by linarith only [bounds.1])
      (show -(-9:ℝ)<v by linarith only [fastV]) (by norm_num)
      (show (8-(-9:ℝ))*7<(8+v)*(1/2000) by linarith only [fastV])
      diagnostic_near_east (by
        intro _ _ _ _
        norm_num [diagnosticMirrors,CapSliceDiagnostics.layout,ObtuseRationalEscapeChecks.QMirror.real,
          ReflectingBranchCertificate.point])
    have short := noSecond.2 w b path
    omega
  intro member
  exact closure_minimal fails isClosed_empty (isOpen_Ioi.inter_closure ⟨large,member⟩)

#print axioms diagnostic_far_east_gap

end OMA.S_mo_286155.ObtuseFarCapEastGap
