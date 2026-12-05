import ObtuseNearLowerGapFan

namespace OMA.S_mo_286155.ObtuseNearLeftGapFan

open TrapezoidBase ObtuseWedgePhase ObtuseDirectTipAim ObtuseDirectTipEscape
open ObtuseRightTipAngleIntervals
open MirrorEndpointEvents MirrorTipConventions MirrorInteriorLeg AdaptiveApex
open ObtuseNearLowerGapFan MirrorEndpointPerturbation

/-- The signed clearance to the right support at height L,
multiplied by the downward speed of a descending ray. -/
noncomputable def descendingCutMargin (origin : Point) (q L : ℝ) (v : Point) : ℝ :=
  (q*L-origin.1)*(-v.2)-(origin.2-L)*v.1

theorem descending_cut_margin_advance (origin v : Point) (q L t : ℝ) :
    descendingCutMargin (advance origin v t) q L v=descendingCutMargin origin q L v := by
  dsimp [descendingCutMargin,advance]
  ring

/-- A ray that starts to the left of the right support and clears it
at the cutoff stays on its left side until it descends past the cutoff. -/
theorem descending_stays_left_above_cut {o v : Point} {q L t : ℝ}
    (start : sideValue q o<0) (down : v.2<0) (room : 0<descendingCutMargin o q L v)
    (time : 0≤t) (height : L≤(advance o v t).2) :
    sideValue q (advance o v t)<0 := by
  rw [sideValue_advance]
  by_cases outward : 0≤sideValue q v
  · have available : t*(-v.2)≤o.2-L := by
      dsimp [advance] at height
      linarith only [height]
    have travelled := mul_le_mul_of_nonneg_right available outward
    have weighted : (-v.2)*(sideValue q o+t*sideValue q v)<0 := by
      dsimp [sideValue,descendingCutMargin] at travelled room ⊢
      nlinarith only [travelled,room]
    by_contra! inside
    exact (mul_nonneg (neg_pos.mpr down).le inside).not_gt weighted
  · exact add_neg_of_neg_of_nonpos start (mul_nonpos_of_nonneg_of_nonpos time (le_of_not_ge outward))

private theorem only_left_after_near {ms : Fin 4 → Mirror} {p q H K c u L : ℝ}
    (geo : Layout ms p q H K) (start : c<q*H)
    (room : c+(H-L)*u<q*L) (rightLow : ∀ z∈(ms 1).closedSegment, L≤z.2)
    {i : Fin 4} {s : ℝ} (hit : ClosedContact ⟨(c,H),(u,-1)⟩ (ms i) s) :
    i=0 := by
  rcases index_values i with rfl | rfl | rfl | rfl
  · rfl
  · have high := rightLow _ hit.2.1
    have origin : sideValue q (c,H)<0 := sub_neg.mpr start
    have margin : 0<descendingCutMargin (c,H) q L (u,-1) := by
      dsimp [descendingCutMargin]
      nlinarith only [room]
    have clear := descending_stays_left_above_cut origin (by norm_num : (-1:ℝ)<0)
      margin hit.1.le high
    exact (clear.ne (side_at_closed_point geo.right hit.2.1)).elim
  · have level := level_at_closed_point geo.near hit.2.1
    norm_num [advance] at level
    linarith only [level,hit.1]
  · have level := level_at_closed_point geo.far hit.2.1
    norm_num [advance] at level
    linarith only [level,hit.1,geo.heights]

/-- A left reflection can occur above the right mirror's lower tip.
Its line, unfolded to the virtual source, still escapes when the
incoming and outgoing rays both clear the right support at the cut. -/
theorem escape_after_near_and_possible_left {ms : Fin 4 → Mirror}
    {p q H K x Y u L : ℝ} (geo : Layout ms p q H K) (top : p<q)
    (cut : 0≤L)
    (left : p*H<x+(Y-H)*u) (right : x+(Y-H)*u<q*H)
    (before : x+(Y-L)*u<q*L)
    (rightLow : ∀ z∈(ms 1).closedSegment, L≤z.2)
    (down : (reflected (ms 0) (u,-1)).2<0)
    (after : 0<descendingCutMargin (ObtuseTwoGlue.image (ms 0) (x,Y)) q L
      (reflected (ms 0) (u,-1))) :
    EscapesWithReflectingTips ms ⟨(x+(Y-H)*u,H),(u,-1)⟩ := by
  let r : Ray := ⟨(x+(Y-H)*u,H),(u,-1)⟩
  have rightCut : r.origin.1+(H-L)*u<q*L := by
    dsimp [r]
    nlinarith only [before]
  have onlyLeft (i : Fin 4) (s : ℝ) (hit : ClosedContact r (ms i) s) : i=0 :=
    only_left_after_near geo right rightCut rightLow hit
  by_cases turns : ∃ s, ClosedContact r (ms 0) s
  · obtain ⟨s,hit⟩ := turns
    let a := afterHit r (ms 0) s
    have first : ClosedFirst ms r 0 s := by
      refine ⟨hit,?_⟩
      intro j t early contact
      obtain rfl := onlyLeft j t contact
      exact early.ne (closed_contact_time_unique contact hit)
    have aOrigin : a.origin=advance r.origin r.direction s := rfl
    have aDirection : a.direction=reflected (ms 0) (u,-1) := rfl
    have leftOrigin : sideValue p a.origin=0 := side_at_closed_point geo.left hit.2.1
    have startIn : 0<sideValue p r.origin := sub_pos.mpr left
    have enter : sideValue p r.direction<0 := by
      have side := leftOrigin
      rw [aOrigin,sideValue_advance] at side
      by_contra! wrong
      exact (add_pos_of_pos_of_nonneg startIn (mul_nonneg hit.1.le wrong)).ne' side
    have leave : 0<sideValue p a.direction := by
      change 0<sideValue p (reflected (ms 0) r.direction)
      rw [own_turn geo.left]
      exact neg_pos.mpr enter
    have below : a.origin.2<H := by
      change H+s*(-1)<H
      linarith only [hit.1]
    have virtualOrigin : r.origin=advance (x,Y) (u,-1) (Y-H) := by
      apply Prod.ext
      · rfl
      · dsimp [r,advance]
        ring
    have reflectedPosition := ObtuseTwoGlue.image_advance (ms 0) r.origin r.direction s
    rw [ObtuseTwoGlue.image_fixes_closed (ms 0) _ hit.2.1] at reflectedPosition
    have virtualPosition : ObtuseTwoGlue.image (ms 0) r.origin=
        advance (ObtuseTwoGlue.image (ms 0) (x,Y)) a.direction (Y-H) := by
      rw [virtualOrigin,ObtuseTwoGlue.image_advance,aDirection]
    have room : 0<descendingCutMargin a.origin q L a.direction := by
      rw [aOrigin,reflectedPosition]
      change 0<descendingCutMargin (advance (ObtuseTwoGlue.image (ms 0) r.origin) a.direction s)
        q L a.direction
      rw [descending_cut_margin_advance,virtualPosition,descending_cut_margin_advance,aDirection]
      exact after
    apply reflect_and_escape first
    refine ⟨[],a,.nil _,?_,?_⟩
    · intro stopped
      exact leave.ne' (by simp [stopped,sideValue])
    · intro j t next
      let z := advance a.origin a.direction t
      have decreases : z.2<a.origin.2 :=
        add_lt_of_neg_right _ (mul_neg_of_pos_of_neg next.1 down)
      rcases index_values j with rfl | rfl | rfl | rfl
      · have onLeft := side_at_closed_point geo.left next.2.1
        rw [sideValue_advance,leftOrigin,zero_add] at onLeft
        exact (mul_pos next.1 leave).ne' onLeft
      · have high := rightLow z next.2.1
        have positive : 0<a.origin.2 := cut.trans_lt (high.trans_lt decreases)
        have negative : sideValue q a.origin<0 := by
          have atLeft := sub_eq_zero.mp leftOrigin
          exact sub_neg.mpr (atLeft.trans_lt (mul_lt_mul_of_pos_right top positive))
        have clear := descending_stays_left_above_cut negative down room next.1.le high
        exact clear.ne (side_at_closed_point geo.right next.2.1)
      · exact (decreases.trans below).ne (level_at_closed_point geo.near next.2.1)
      · exact (decreases.trans (below.trans geo.heights)).ne
          (level_at_closed_point geo.far next.2.1)
  · refine ⟨[],r,.nil _,?_,?_⟩
    · intro stopped
      have zero : (-1:ℝ)=0 := congrArg Prod.snd stopped
      norm_num at zero
    · intro j t hit
      obtain rfl := onlyLeft j t hit
      exact turns ⟨t,hit⟩

/-- The incoming and reflected cut tests certify a launch from the
original source, provided the first hit is inside the lower mirror. -/
theorem escape_of_near_left_gap {ms : Fin 4 → Mirror} {p q H K x y L u : ℝ}
    (geo : Layout ms p q H K) (top : p<q)
    (below : y<H) (left : p*y<x) (right : x<q*y) (cut : 0≤L)
    (rightLow : ∀ z∈(ms 1).closedSegment, L≤z.2)
    (lo : max (p*H) (min (ms 2).startPoint.1 (ms 2).endPoint.1)<x+(H-y)*u)
    (hi : x+(H-y)*u<min (q*H) (max (ms 2).startPoint.1 (ms 2).endPoint.1))
    (before : x+(2*H-y-L)*u<q*L)
    (down : (reflected (ms 0) (u,-1)).2<0)
    (after : 0<descendingCutMargin (ObtuseTwoGlue.image (ms 0) (x,2*H-y)) q L
      (reflected (ms 0) (u,-1))) :
    EscapesWithReflectingTips ms ⟨(x,y),(u,1)⟩ := by
  obtain ⟨insideLeft,capLo⟩ := max_lt_iff.mp lo
  obtain ⟨insideRight,capHi⟩ := lt_min_iff.mp hi
  have lands := (ObtuseCornerReduction.horizontal_closed geo.near _).mpr ⟨capLo.le,capHi.le⟩
  have first := first_near_of_inside_landing geo below left right insideLeft insideRight lands
  apply reflect_and_escape first
  have bounce : afterHit ⟨(x,y),(u,1)⟩ (ms 2) (H-y)=⟨(x+(H-y)*u,H),(u,-1)⟩ := by
    unfold afterHit
    rw [reflected_base geo.near u 1]
    apply ray_eq
    · apply Prod.ext
      · rfl
      · dsimp [advance]
        ring
    · rfl
  rw [bounce]
  have eq : 2*H-y-H=H-y := by ring
  have escapes := escape_after_near_and_possible_left geo top cut
    (eq.symm ▸ insideLeft) (eq.symm ▸ insideRight) before rightLow down after
  rwa [eq] at escapes

private theorem upper_affine_near {a b c u : ℝ} (good : a+b*u<c) :
    HoldsNear u (fun v => a+b*v<c) := by
  apply (affine_positive (a := c-a) (b := -b) ?_).imp
  · intro v bound
    linarith only [bound]
  · linarith only [good]

private theorem lower_affine_near {a b c u : ℝ} (good : c<a+b*u) :
    HoldsNear u (fun v => c<a+b*v) := by
  apply (affine_positive (a := a-c) (b := b) ?_).imp
  · intro v bound
    linarith only [bound]
  · linarith only [good]

private theorem descending_margin_is_affine (a : AffineDirection) (A : Point) (q L u : ℝ) :
    descendingCutMargin A q L (a.eval u)=
      descendingCutMargin A q L a.offset+descendingCutMargin A q L a.rate*u := by
  dsimp [descendingCutMargin,AffineDirection.eval]
  ring

/-- The strict tests are affine in the launch slope, including the
clearance after a possible earlier left tilt reflection. -/
theorem open_fan_after_near_and_left {ms : Fin 4 → Mirror} {p q H K x y L u : ℝ}
    (geo : Layout ms p q H K) (top : p<q)
    (below : y<H) (left : p*y<x) (right : x<q*y) (cut : 0≤L)
    (rightLow : ∀ z∈(ms 1).closedSegment, L≤z.2)
    (lo : max (p*H) (min (ms 2).startPoint.1 (ms 2).endPoint.1)<x+(H-y)*u)
    (hi : x+(H-y)*u<min (q*H) (max (ms 2).startPoint.1 (ms 2).endPoint.1))
    (before : x+(2*H-y-L)*u<q*L)
    (down : (reflected (ms 0) (u,-1)).2<0)
    (after : 0<descendingCutMargin (ObtuseTwoGlue.image (ms 0) (x,2*H-y)) q L
      (reflected (ms 0) (u,-1))) :
    EscapeFan ms (x,y) := by
  let f := (⟨(0,-1),(1,0)⟩ : AffineDirection).turn (ms 0)
  let A := ObtuseTwoGlue.image (ms 0) (x,2*H-y)
  have fEq (v : ℝ) : f.eval v=reflected (ms 0) (v,-1) := by
    dsimp only [f]
    rw [affine_direction_turn_eval]
    simp [AffineDirection.eval]
  have downNear : HoldsNear u (fun v => (f.eval v).2<0) := by
    have center : (f.eval u).2<0 := by rwa [fEq]
    exact upper_affine_near center
  have marginNear : HoldsNear u (fun v => 0<descendingCutMargin A q L (f.eval v)) := by
    have center : 0<descendingCutMargin A q L (f.eval u) := by rwa [fEq]
    rw [descending_margin_is_affine] at center
    exact (affine_positive center).imp fun v positive =>
      (descending_margin_is_affine f A q L v).symm ▸ positive
  obtain ⟨ε,εPos,all⟩ := (lower_affine_near lo).and ((upper_affine_near hi).and
    ((upper_affine_near before).and (downNear.and marginNear)))
  refine ⟨(u,1),(1,0),ε,εPos,by norm_num [orientedArea],?_⟩
  intro e span
  let v := u+e
  have close : |v-u|<ε := by
    simpa only [v,add_sub_cancel_left,abs_of_pos span.1] using span.2
  obtain ⟨capLo,capHi,initial,descending,margin⟩ := all v close
  rw [fEq] at descending margin
  have coords : advance (u,1) (1,0) e=(v,1) := by simp [advance,v,add_comm]
  rw [coords]
  exact escape_of_near_left_gap geo top below left right cut rightLow
    capLo capHi initial descending margin

private noncomputable def exampleLeft : Mirror :=
  ⟨(1/2,-1),(-5/4,5/2),by intro same; have x := congrArg Prod.fst same; norm_num at x⟩

private noncomputable def exampleRight : Mirror :=
  ⟨(3/2,1/2),(9,3),by intro same; have x := congrArg Prod.fst same; norm_num at x⟩

private noncomputable def exampleNear : Mirror :=
  ⟨(-19/20,2),(5,2),by intro same; have x := congrArg Prod.fst same; norm_num at x⟩

private noncomputable def exampleFar : Mirror :=
  ⟨(-6,4),(10,4),by intro same; have x := congrArg Prod.fst same; norm_num at x⟩

noncomputable def earlyLeftExample (i : Fin 4) : Mirror :=
  if i=0 then exampleLeft else if i=1 then exampleRight else if i=2 then exampleNear else exampleFar

private theorem example_at_left : earlyLeftExample 0=exampleLeft := rfl
private theorem example_at_right : earlyLeftExample 1=exampleRight := rfl
private theorem example_at_near : earlyLeftExample 2=exampleNear := rfl
private theorem example_at_far : earlyLeftExample 3=exampleFar := rfl

private theorem example_layout : Layout earlyLeftExample (-(1/2)) 3 2 4 := by
  constructor <;> norm_num [side,base,example_at_left,example_at_right,example_at_near,
    example_at_far,exampleLeft,exampleRight,exampleNear,exampleFar]

theorem early_left_example_disjoint (i j : Fin 4) (different : i≠j) :
    Disjoint (earlyLeftExample i).closedSegment (earlyLeftExample j).closedSegment := by
  apply Set.disjoint_left.mpr
  intro z onI onJ
  obtain ⟨a,loA,hiA,atA⟩ := onI
  obtain ⟨b,loB,hiB,atB⟩ := onJ
  have X := congrArg Prod.fst (atA.symm.trans atB)
  have Y := congrArg Prod.snd (atA.symm.trans atB)
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> try exact different rfl
  all_goals
    norm_num [advance,Mirror.tangent,example_at_left,example_at_right,example_at_near,
      example_at_far,exampleLeft,exampleRight,exampleNear,exampleFar] at X Y <;>
    linarith only [loA,hiA,loB,hiB,X,Y]

private theorem example_right_low (z : Point) (on : z∈(earlyLeftExample 1).closedSegment) :
    (1/2:ℝ)≤z.2 := by
  have low := (ObtusePairedTipContinuations.closed_point_height_bounds on).1
  norm_num [example_at_right,exampleRight,min_def] at low
  exact low

private theorem example_reflected_image :
    ObtuseTwoGlue.image (earlyLeftExample 0) (-(1/5),3)=(-(57/25),49/25) := by
  norm_num [ObtuseTwoGlue.image,RaySegmentTest.toward,reflected,dot,advance,
    Mirror.tangent,example_at_left,exampleLeft]

private theorem example_reflected_direction (u : ℝ) :
    reflected (earlyLeftExample 0) (u,-1)=((4-3*u)/5,(-3-4*u)/5) := by
  apply Prod.ext <;> norm_num [reflected,dot,advance,Mirror.tangent,example_at_left,exampleLeft] <;> ring

theorem early_left_example_covers_both_projections :
    let l := max (earlyLeftExample 0).startPoint.2 (earlyLeftExample 0).endPoint.2
    let r := max (earlyLeftExample 1).startPoint.2 (earlyLeftExample 1).endPoint.2
    let a : ℝ := -(1/5)
    let cₗ := a+(2-1)*(((-(1/2))*l-a)/(l-1))
    let cᵣ := a+(2-1)*((3*r-a)/(r-1))
    2<l ∧ 2<r ∧
      min (earlyLeftExample 2).startPoint.1 (earlyLeftExample 2).endPoint.1<cₗ ∧
      cᵣ<max (earlyLeftExample 2).startPoint.1 (earlyLeftExample 2).endPoint.1 := by
  norm_num [example_at_left,example_at_right,example_at_near,exampleLeft,exampleRight,
    exampleNear,max_def,min_def]

/-- Every direction in this interval escapes in a disjoint layout with
both tall tip projections covered by the lower horizontal mirror. -/
theorem early_left_example_escape {u : ℝ} (lo : -(11/39)<u) (hi : u< -(1/50)) :
    EscapesWithReflectingTips earlyLeftExample ⟨(-(1/5),1),(u,1)⟩ := by
  apply escape_of_near_left_gap (L := 1/2) example_layout
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact example_right_low
  · norm_num [example_at_near,exampleNear,max_def,min_def]
    linarith only [lo]
  · norm_num [example_at_near,exampleNear,max_def,min_def]
    linarith only [hi]
  · norm_num
    linarith only [hi]
  · rw [example_reflected_direction]
    dsimp
    linarith only [lo]
  · norm_num [example_reflected_image,example_reflected_direction,descendingCutMargin]
    linarith only [lo]

/-- In the example, the left mirror really is the next contact and it
occurs strictly above the right mirror's lower tip. -/
theorem early_left_example_first_bounce_heights {u : ℝ}
    (lo : -(11/39)<u) (hi : u< -(1/50)) :
    let r : Ray := ⟨(-(1/5),1),(u,1)⟩
    let a := afterHit r (earlyLeftExample 2) 1
    ClosedFirst earlyLeftExample r 2 1 ∧
      ∃ t, ClosedFirst earlyLeftExample a 0 t ∧
        (1/2:ℝ)<(advance a.origin a.direction t).2 := by
  let r : Ray := ⟨(-(1/5),1),(u,1)⟩
  let a := afterHit r (earlyLeftExample 2) 1
  have insideLeft : (-(1/2):ℝ)*2< -(1/5)+(2-1)*u := by linarith only [lo]
  have insideRight : -(1/5)+(2-1)*u<(3:ℝ)*2 := by linarith only [hi]
  have lands : (-(1/5)+(2-1)*u,2)∈(earlyLeftExample 2).closedSegment := by
    apply (ObtuseCornerReduction.horizontal_closed example_layout.near _).mpr
    norm_num [example_at_near,exampleNear,min_def,max_def]
    constructor <;> linarith only [lo,hi]
  have first : ClosedFirst earlyLeftExample r 2 1 := by
    simpa only [sub_self,show (2:ℝ)-1=1 by norm_num] using
      first_near_of_inside_landing example_layout (by norm_num : (1:ℝ)<2)
        (by norm_num : (-(1/2):ℝ)*1< -(1/5)) (by norm_num : (-(1/5):ℝ)<3*1)
        insideLeft insideRight lands
  have aEq : a=⟨(-(1/5)+u,2),(u,-1)⟩ := by
    dsimp only [a,afterHit,r]
    rw [reflected_base example_layout.near u 1]
    norm_num [advance]
  refine ⟨first,?_⟩
  let t := (4/5+u)/(1/2-u)
  have den : 0<(1/2:ℝ)-u := by linarith only [hi]
  have tPos : 0<t := div_pos (by linarith only [lo]) den
  have tBound : t<3/2 := (div_lt_iff₀ den).mpr (by linarith only [hi])
  have clock : t*(1/2-u)=4/5+u := div_mul_cancel₀ _ den.ne'
  have reaches : advance (-(1/5)+u,2) (u,-1) t=((-(1/2))*(2-t),2-t) := by
    apply Prod.ext <;> dsimp [advance] <;> nlinarith only [clock]
  have inMirror : ((-(1/2))*(2-t),2-t)∈(earlyLeftExample 0).closedSegment := by
    apply tilted_closed example_layout.left <;>
      norm_num [example_at_left,exampleLeft,min_def,max_def] <;>
      linarith only [tPos,tBound]
  have contact : ClosedContact a (earlyLeftExample 0) t := by
    rw [aEq]
    refine ⟨tPos,reaches.symm ▸ inMirror,transverse_to_tilt example_layout.left ?_⟩
    dsimp [sideValue]
    linarith only [hi]
  refine ⟨t,⟨contact,?_⟩,?_⟩
  · intro j s earlier other
    change ClosedContact a (earlyLeftExample j) s at other
    have descent := aEq ▸ other
    have jEq := only_left_after_near (L := 1/2) example_layout
      (by linarith only [hi]) (by linarith only [hi]) example_right_low descent
    subst j
    exact earlier.ne (closed_contact_time_unique other contact)
  · change (1/2:ℝ)<(advance a.origin a.direction t).2
    rw [aEq,reaches]
    dsimp
    linarith only [tBound]

#print axioms descending_stays_left_above_cut
#print axioms escape_after_near_and_possible_left
#print axioms escape_of_near_left_gap
#print axioms open_fan_after_near_and_left
#print axioms early_left_example_disjoint
#print axioms early_left_example_covers_both_projections
#print axioms early_left_example_escape
#print axioms early_left_example_first_bounce_heights

end OMA.S_mo_286155.ObtuseNearLeftGapFan
