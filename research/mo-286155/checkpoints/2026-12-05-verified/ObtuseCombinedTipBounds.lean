import ObtuseTwoTiltOverlap

namespace OMA.S_mo_286155.ObtuseCombinedTipBounds

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseReflectingHorizontalAlignment ObtuseMixedProjection ObtuseTwoTiltOverlap
open MirrorSlopeSigns MirrorSlopePaths ObtuseEscapeBands ObtuseMirrorPriority

/-- In an obtuse wedge, a shared contact with the left tilt and
lower cap after the first right reflection requires an explicit
minimum source height. The bound does not depend on its horizontal
coordinate inside the right support. -/
theorem mixed_contacts_after_right_source_floor {n : ℕ} {ms : Fin n → Mirror}
    {Q : Fin n} {m c : Mirror} {r a : Ray} {p q H t u : ℝ}
    (path : ClosedFollows ms [Q] r a)
    (ordered : p<q) (obtuse : 1+p*q≤0) (rightLine : side (ms Q) q 0)
    (qPositive : 0<q) (inside : sideValue q r.origin<0) (below : r.origin.2<H)
    (leftVirtual : 0<sideValue p (virtualSource ([Q].map ms) r.origin))
    (tilt : side m p 0) (flat : base c H)
    (capStart : p*H<min c.startPoint.1 c.endPoint.1)
    (tiltHit : ClosedContact a m t) (capHit : ClosedContact a c u) :
    let T := max m.startPoint.2 m.endPoint.2
    let offset := min c.startPoint.1 c.endPoint.1-p*H
    H<T ∧ offset*T/(offset+(q-p)*(T-H))<r.origin.2 ∧
      offset<(q-p)*r.origin.2 ∧
      H+offset*(H-r.origin.2)/((q-p)*r.origin.2-offset)<T := by
  let source := virtualSource ([Q].map ms) r.origin
  let x := r.origin.1
  let y := r.origin.2
  let T := max m.startPoint.2 m.endPoint.2
  let offset := min c.startPoint.1 c.endPoint.1-p*H
  let kick := AcuteCapRates.kick q x y
  have sourceEq : source=AcuteCapRates.turn q x y := by
    change ObtuseTwoGlue.image (ms Q) r.origin=_
    rw [ObtuseTipProjectionPair.image_eq_reflected_of_support rightLine]
    exact (Prod.eta r.origin) ▸ AcuteCapRates.reflection rightLine x y
  have insideBefore : x<q*y := sub_neg.mp inside
  have kickPos : 0<kick := div_pos (mul_pos (by norm_num) (sub_pos.mpr insideBefore)) (AcuteCapRates.denom_pos q)
  have yLess : source.2<y := by
    rw [sourceEq]
    change y-q*kick<y
    linarith only [mul_pos qPositive kickPos]
  have smaller : sideValue p source<(q-p)*y := by
    rw [sourceEq]
    change x+kick-p*(y-q*kick)<(q-p)*y
    have shrinks := mul_nonpos_of_nonneg_of_nonpos kickPos.le obtuse
    nlinarith only [insideBefore,shrinks]
  have virtualBelow : source.2<H := yLess.trans below
  obtain ⟨_,above,projected⟩ :=
    mixed_contacts_cap_first path tilt flat tiltHit capHit virtualBelow leftVirtual capStart
  have tHigh : H<T :=
    above.trans_le (ObtuseBelowTipMargin.closed_height_bounds tiltHit.2.1).2
  have offsetPos : 0<offset := sub_pos.mpr capStart
  have plane : offset*(T-source.2)≤sideValue p source*(T-H) := by
    have divBound : offset≤sideValue p source*(T-H)/(T-source.2) := by
      change min c.startPoint.1 c.endPoint.1≤projectTilt p H source T at projected
      dsimp [projectTilt] at projected
      dsimp [offset]
      linarith only [projected]
    exact (le_div_iff₀ (sub_pos.mpr (virtualBelow.trans tHigh))).mp divBound
  have bound : offset*(T-y)<(q-p)*y*(T-H) :=
    ((mul_lt_mul_of_pos_left (sub_lt_sub_left yLess T) offsetPos).trans_le plane).trans
      (mul_lt_mul_of_pos_right smaller (sub_pos.mpr tHigh))
  have width : 0<offset+(q-p)*(T-H) :=
    add_pos offsetPos (mul_pos (sub_pos.mpr ordered) (sub_pos.mpr tHigh))
  have floor : offset*T/(offset+(q-p)*(T-H))<y := by
    apply (div_lt_iff₀ width).mpr
    nlinarith only [bound]
  have aboveCap : offset*(T-H)<offset*(T-y) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_left below T) offsetPos
  have room : offset<(q-p)*y :=
    lt_of_mul_lt_mul_right (aboveCap.trans bound) (sub_nonneg.mpr tHigh.le)
  have minimumTop : H+offset*(H-y)/((q-p)*y-offset)<T := by
    have cut : offset*(H-y)/((q-p)*y-offset)<T-H := by
      apply (div_lt_iff₀ (sub_pos.mpr room)).mpr
      nlinarith only [bound]
    linarith only [cut]
  exact ⟨tHigh,floor,room,minimumTop⟩

/-- An open interval of launches reaches a common mirror word and
has at most two candidates in the remaining priority order. Neither
candidate on its own spans the interval. -/
structure TwoCandidateChart {n : ℕ} (ms : Fin n → Mirror) (o : Point)
    (word : List (Fin n)) (last first second : Fin n) where
  lo : ℝ
  hi : ℝ
  before : List (Fin n)
  after : List (Fin n)
  wide : lo<hi
  atLast : some last=word.getLast?
  priority : (before++last::after).Perm (List.finRange n)
  sorted : (before++last::after).Pairwise (fun i k => ∀ u∈Set.Icc lo hi,
    Present o (copy ms word) u i → Present o (copy ms word) u k →
      time o (copy ms word i) u≤time o (copy ms word k) u)
  reached : ∀ u, lo<u → u<hi → ∃ a, ClosedFollows ms word ⟨o,(1,u)⟩ a
  only : ∀ i∈after, i=first ∨ i=second
  noSpans : ∀ i∈after, (contactBand o (copy ms word i) (lo,hi)).contains lo →
    (contactBand o (copy ms word i) (lo,hi)).2<hi

/-- Trapping a reachable two-candidate interval forces an actual
ray with both of its remaining prospective contacts. -/
theorem TwoCandidateChart.trapped_has_shared_contact {n : ℕ} {ms : Fin n → Mirror} {o : Point}
    {word : List (Fin n)} {j P Q : Fin n} (chart : TwoCandidateChart ms o word j P Q)
    (disjoint : ∀ i k, i≠k → Disjoint (ms i).closedSegment (ms k).closedSegment)
    (trapped : ∀ u, chart.lo<u → u<chart.hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩) :
    ∃ u, chart.lo<u ∧ u<chart.hi ∧ ∃ a t s, ClosedFollows ms word ⟨o,(1,u)⟩ a ∧
      ClosedContact a (ms P) t ∧ ClosedContact a (ms Q) s := by
  by_contra denied
  have noOverlap (pAfter : P∈chart.after) (qAfter : Q∈chart.after)
      (u : ℝ) (loU : chart.lo<u) (uHi : u<chart.hi)
      (pBand : (contactBand o (copy ms word P) (chart.lo,chart.hi)).contains u)
      (qBand : (contactBand o (copy ms word Q) (chart.lo,chart.hi)).contains u) : False := by
    obtain ⟨a,path⟩ := chart.reached u loU uHi
    have inside : Band.contains (chart.lo,chart.hi) u := ⟨loU.le,uHi.le⟩
    have order := chart.sorted.imp (fun sorted => sorted u ⟨loU.le,uHi.le⟩)
    obtain ⟨t,pHit⟩ :=
      (physical_contact_iff_after path chart.atLast inside disjoint chart.priority order).mpr ⟨pAfter,pBand⟩
    obtain ⟨s,qHit⟩ :=
      (physical_contact_iff_after path chart.atLast inside disjoint chart.priority order).mpr ⟨qAfter,qBand⟩
    exact denied ⟨u,loU,uHi,a,t,s,path,pHit,qHit⟩
  obtain ⟨u,lower,upper,escape⟩ := escape_when_only_disjoint_bands chart.wide chart.atLast disjoint chart.priority
    chart.sorted chart.reached chart.only noOverlap chart.noSpans
  exact trapped u lower upper escape

/-- If both first-reflection charts are fully trapped, the same
left mirror must extend far enough above and below the apex to
satisfy the two independent overlap constraints. -/
theorem trapped_pair_of_charts_requires_left_extents {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {P Q C : Fin n} {p q H : ℝ}
    (rightChart : TwoCandidateChart ms o [Q] Q P C)
    (capChart : TwoCandidateChart ms o [C] C P Q)
    (disjoint : ∀ i k, i≠k → Disjoint (ms i).closedSegment (ms k).closedSegment)
    (trapped : ∀ u, (rightChart.lo<u ∧ u<rightChart.hi) ∨ (capChart.lo<u ∧ u<capChart.hi) →
      ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩)
    (obtuse : 1+p*q≤0) (pNegative : p<0) (qPositive : 0<q)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (cap : base (ms C) H)
    (insideLeft : 0<sideValue p o) (insideRight : sideValue q o<0) (below : o.2<H)
    (leftVirtual : 0<sideValue p (virtualSource ([Q].map ms) o))
    (capStart : p*H<min (ms C).startPoint.1 (ms C).endPoint.1)
    (rightLow : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2) :
    let T := max (ms P).startPoint.2 (ms P).endPoint.2
    let D := -min (ms P).startPoint.2 (ms P).endPoint.2
    let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
    let offset := min (ms C).startPoint.1 (ms C).endPoint.1-p*H
    (D*p+L*q)*(2*H-o.2)+D*(q-p)*L≤(D+L)*o.1 ∧
      H<T ∧ offset*T/(offset+(q-p)*(T-H))<o.2 ∧
      H+offset*(H-o.2)/((q-p)*o.2-offset)<T := by
  obtain ⟨_,_,_,za,_,_,rightPath,leftAfterRight,capAfterRight⟩ :=
    rightChart.trapped_has_shared_contact disjoint (fun u lower upper => trapped u (.inl ⟨lower,upper⟩))
  obtain ⟨_,_,_,zb,_,_,capPath,leftAfterCap,rightAfterCap⟩ :=
    capChart.trapped_has_shared_contact disjoint (fun u lower upper => trapped u (.inr ⟨lower,upper⟩))
  have low := two_tilt_contacts_after_cap_source_bound capPath cap below pNegative qPositive
    insideLeft insideRight left right leftAfterCap rightAfterCap rightLow
  obtain ⟨height,floor,_,top⟩ := mixed_contacts_after_right_source_floor rightPath
    (pNegative.trans qPositive) obtuse right qPositive insideRight below leftVirtual left cap capStart
    leftAfterRight capAfterRight
  exact ⟨low,height,floor,top⟩

/-- If either extent inequality fails, one of the two reachable
launch intervals has an escaping direction. -/
theorem escape_of_first_reflection_chart_shortfall {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {P Q C : Fin n} {p q H : ℝ}
    (rightChart : TwoCandidateChart ms o [Q] Q P C)
    (capChart : TwoCandidateChart ms o [C] C P Q)
    (disjoint : ∀ i k, i≠k → Disjoint (ms i).closedSegment (ms k).closedSegment)
    (obtuse : 1+p*q≤0) (pNegative : p<0) (qPositive : 0<q)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (cap : base (ms C) H)
    (insideLeft : 0<sideValue p o) (insideRight : sideValue q o<0) (below : o.2<H)
    (leftVirtual : 0<sideValue p (virtualSource ([Q].map ms) o))
    (capStart : p*H<min (ms C).startPoint.1 (ms C).endPoint.1)
    (rightLow : 0<min (ms Q).startPoint.2 (ms Q).endPoint.2)
    (shortfall : let T := max (ms P).startPoint.2 (ms P).endPoint.2
      let D := -min (ms P).startPoint.2 (ms P).endPoint.2
      let L := min (ms Q).startPoint.2 (ms Q).endPoint.2
      let offset := min (ms C).startPoint.1 (ms C).endPoint.1-p*H
      (D+L)*o.1<(D*p+L*q)*(2*H-o.2)+D*(q-p)*L ∨
        T≤H ∨ o.2≤offset*T/(offset+(q-p)*(T-H)) ∨
        T≤H+offset*(H-o.2)/((q-p)*o.2-offset)) :
    ∃ u, ((rightChart.lo<u ∧ u<rightChart.hi) ∨ (capChart.lo<u ∧ u<capChart.hi)) ∧
      EscapesWithReflectingTips ms ⟨o,(1,u)⟩ := by
  by_contra denied
  have trapped (u : ℝ) (inside : (rightChart.lo<u ∧ u<rightChart.hi) ∨
      (capChart.lo<u ∧ u<capChart.hi)) : ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩ :=
    fun escape => denied ⟨u,inside,escape⟩
  obtain ⟨depth,tall,above,enough⟩ :=
    trapped_pair_of_charts_requires_left_extents rightChart capChart disjoint trapped
      obtuse pNegative qPositive left right cap insideLeft insideRight below leftVirtual capStart rightLow
  rcases shortfall with low | short | lower | upper
  · exact depth.not_gt low
  · exact tall.not_ge short
  · exact above.not_ge lower
  · exact enough.not_ge upper

open ObtusePrefixSlopeCells RaySegmentTest

/-- An exact layout from the short-left-mirror survey with a
one-reflection escape through the gap between the tilted mirrors. -/
noncomputable def shortLeftScene (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨((21/100), (-7/50)), ((-663/200), (221/100)), by intro equal; norm_num at equal⟩
  | 1 => ⟨((221/500), (1/5)), ((663/50), 6), by intro equal; norm_num at equal⟩
  | 2 => ⟨((-117/100), 1), ((187/100), 1), by intro equal; norm_num at equal⟩
  | _ => ⟨((-443/50), (553/100)), ((113013/10000), (553/100)), by intro equal; norm_num at equal⟩

noncomputable def shortLeftLaunch : Ray := ⟨((101/100), (91/100)), ((-9/14), 1)⟩

private noncomputable def shortLeftExit : Ray := ⟨((1333/1400), 1), ((-9/14), -1)⟩

private theorem val_zero : (0 : Fin 4).val=0 := rfl
private theorem val_one : (1 : Fin 4).val=1 := rfl
private theorem val_two : (2 : Fin 4).val=2 := rfl
private theorem val_three : (3 : Fin 4).val=3 := rfl

private theorem complete (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have bound := i.isLt
  have possibilities : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases possibilities with h | h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (Fin.ext h)))

private theorem shortLeftFirst : ClosedFirst shortLeftScene shortLeftLaunch 2 (9/100) := by
  constructor
  · norm_num [closed_contact_determinants,shortLeftLaunch,shortLeftScene,val_two,rayDenominator,
      rayDeterminant,rayHitTime,numerator,orient]
  · intro i t earlier hit
    have checked := closed_contact_determinants.mp hit
    rcases complete i with rfl | rfl | rfl | rfl <;>
      norm_num [shortLeftScene,shortLeftLaunch,val_zero,val_one,val_two,val_three,rayDenominator,
        rayDeterminant,rayHitTime,numerator,orient] at checked
    all_goals linarith only [earlier,checked.1,checked.2]

private theorem shortLeftTurn : shortLeftExit=afterHit shortLeftLaunch (shortLeftScene 2) (9/100) := by
  unfold shortLeftLaunch shortLeftExit afterHit
  congr 1 <;> apply Prod.ext <;> norm_num [advance,shortLeftScene,val_two,reflected,dot,Mirror.tangent]

theorem short_left_escape : EscapesWithReflectingTips shortLeftScene shortLeftLaunch := by
  refine ⟨[2],shortLeftExit,.hit shortLeftFirst (shortLeftTurn ▸ .nil _),?_,?_⟩
  · intro stopped
    have vertical := congrArg Prod.snd stopped
    norm_num [shortLeftExit] at vertical
  · intro i t hit
    have checked := closed_contact_determinants.mp hit
    rcases complete i with rfl | rfl | rfl | rfl <;>
      norm_num [shortLeftScene,shortLeftExit,val_zero,val_one,val_two,val_three,rayDenominator,
        rayDeterminant,rayHitTime,numerator,orient] at checked
    all_goals linarith only [checked.1,checked.2]

/-- The short left mirror does not meet the minimum depth for
a two-tilt overlap after the reflection in this example. -/
theorem short_left_depth_shortfall :
    let source : Point := (101/100,109/100)
    let L := min (shortLeftScene 1).startPoint.2 (shortLeftScene 1).endPoint.2
    let room := sideValue (-3/2) source-((221/100)-(-3/2))*L
    (-min (shortLeftScene 0).startPoint.2 (shortLeftScene 0).endPoint.2)*room<
      L*(-sideValue (221/100) source) := by
  norm_num [shortLeftScene,val_zero,val_one,sideValue]

#print axioms short_left_depth_shortfall

#print axioms short_left_escape

#print axioms escape_of_first_reflection_chart_shortfall

#print axioms mixed_contacts_after_right_source_floor
#print axioms TwoCandidateChart.trapped_has_shared_contact
#print axioms trapped_pair_of_charts_requires_left_extents

end OMA.S_mo_286155.ObtuseCombinedTipBounds
