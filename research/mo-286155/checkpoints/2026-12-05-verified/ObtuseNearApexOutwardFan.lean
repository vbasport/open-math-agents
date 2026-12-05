import ObtuseNearApexEscapeFan

namespace OMA.S_mo_286155.ObtuseNearApexEscape

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg AdaptiveApex MirrorEndpointPerturbation ObtuseHorizontalFrequency
open ObtuseApexEscapeFan ReflectingCornerEscapeFan

private theorem scaled_closed_contact {m : Mirror} {r : Ray} {t c : ℝ} (positive : 0<c) :
    ClosedContact (rescale c r) m (t/c) ↔ ClosedContact r m t := by
  have clock : 0<t/c ↔ 0<t := by rw [lt_div_iff₀ positive,zero_mul]
  have rate : m.sideRate (rescale c r).direction=c*m.sideRate r.direction := by
    dsimp [rescale,Mirror.sideRate]
    ring
  simp [ClosedContact,clock,rescale_position c r t positive.ne',rate,positive.ne']

private theorem closed_contact_from_rescale {m : Mirror} {r : Ray} {s c : ℝ} (positive : 0<c)
    (hit : ClosedContact (rescale c r) m s) : ClosedContact r m (s*c) := by
  apply (scaled_closed_contact positive).mp
  simpa only [mul_div_cancel_right₀ _ positive.ne'] using hit

/-- A positive change of speed preserves the first mirror and divides
the physical flight time by the speed multiplier. -/
theorem rescale_tip_first {n : ℕ} {ms : Fin n → Mirror} {c t : ℝ} {r : Ray} {i : Fin n}
    (positive : 0<c) :
    ClosedFirst ms (rescale c r) i (t/c) ↔ ClosedFirst ms r i t := by
  constructor
  · intro first
    refine ⟨(scaled_closed_contact positive).mp first.1,?_⟩
    intro j s earlier hit
    exact first.2 j (s/c) ((div_lt_div_iff_of_pos_right positive).mpr earlier)
      ((scaled_closed_contact positive).mpr hit)
  · intro first
    refine ⟨(scaled_closed_contact positive).mpr first.1,?_⟩
    intro j s early hit
    exact first.2 j (s*c) ((lt_div_iff₀ positive).mp early)
      (closed_contact_from_rescale positive hit)

/-- Positive velocity rescaling preserves a reflecting-tip itinerary. -/
theorem rescale_tip_follows {n : ℕ} {ms : Fin n → Mirror} {c : ℝ} {r a : Ray}
    {word : List (Fin n)} (positive : 0<c) (walk : ClosedFollows ms word r a) :
    ClosedFollows ms word (rescale c r) (rescale c a) := by
  induction walk with
  | nil => exact .nil _
  | @hit i t word r a first _ ih =>
    exact .hit ((rescale_tip_first positive).mpr first) ((rescale_reflection c r (ms i) t positive.ne').symm ▸ ih)

theorem rescale_tip_escape {n : ℕ} {ms : Fin n → Mirror} {c : ℝ} {r : Ray}
    (positive : 0<c) (escape : EscapesWithReflectingTips ms r) :
    EscapesWithReflectingTips ms (rescale c r) := by
  obtain ⟨word,a,walk,moving,clear⟩ := escape
  have path := rescale_tip_follows positive walk
  refine ⟨word,rescale c a,path,?_,?_⟩
  · intro zero
    apply moving
    exact (Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst zero)).resolve_left positive.ne')
      ((mul_eq_zero.mp (congrArg Prod.snd zero)).resolve_left positive.ne'))
  · intro j s hit
    exact clear j (s*c) (closed_contact_from_rescale positive hit)

private theorem extends_below_apex {m : Mirror} {k : ℝ} (line : side m (-k) 0)
    (apex : (0,0)∈m.reflectingSegment) : min m.startPoint.2 m.endPoint.2<0 := by
  by_contra! above
  obtain ⟨t,tPos,tHi,point⟩ := apex
  have low : 0≤m.startPoint.2 := above.trans (min_le_left _ _)
  have high : 0≤m.endPoint.2 := above.trans (min_le_right _ _)
  have height : 0=(1-t)*m.startPoint.2+t*m.endPoint.2 := by
    have p := congrArg Prod.snd point
    dsimp [advance,Mirror.tangent] at p
    linarith only [p]
  have startZero : m.startPoint.2=0 := by
    by_contra different
    have a := mul_pos (sub_pos.mpr tHi) (lt_of_le_of_ne low (Ne.symm different))
    have b := mul_nonneg tPos.le high
    linarith only [a,b,height]
  have endZero : m.endPoint.2=0 := by
    rw [startZero,mul_zero,zero_add] at height
    exact (mul_eq_zero.mp height.symm).resolve_left tPos.ne'
  exact m.nondegenerate (Prod.ext (by rw [line.1,line.2,startZero,endZero]) (startZero.trans endZero.symm))

/-- A slight move of the near-mirror contact makes the apex leg hit
below the apex and its reflection point strictly outward. -/
theorem open_fan_via_near_cutoff {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (near : (H*x/(2*H-y),H)∈(ms 2).reflectingSegment)
    (cutoff : x≤ObtuseDirectApexRegion.sourceCutoff k q*(2*H-y))
    (disjoint : Disjoint (ms 0).closedSegment (ms 1).closedSegment) : EscapeFan ms (x,y) := by
  let V := 2*H-y
  let S := (H-y)/V
  let a := H*x/V
  have hPos := yPos.trans below
  have vAbove : y<V := by dsimp [V]; linarith only [below]
  have vPos := yPos.trans vAbove
  have sPos : 0<S := div_pos (sub_pos.mpr below) vPos
  have sLt : S<1 := (div_lt_one vPos).mpr (by dsimp [V]; linarith only [hPos])
  have clock : S*V=H-y := div_mul_cancel₀ _ vPos.ne'
  have crop : V+S*(-V)=H := by dsimp [V] at *; nlinarith only [clock]
  have virtualLeft : (-k)*V<x := ((mul_lt_mul_of_neg_left vAbove (neg_neg_of_pos kPos))).trans left
  have virtualRight : x<q*V := right.trans (mul_lt_mul_of_pos_left vAbove qPos)
  obtain ⟨eta,positive,descent⟩ := open_escape_fan_of_cropped_cutoff geo kPos qPos wide
    hPos vPos virtualLeft virtualRight sPos.le sLt crop.le (MirrorSeparation.reflecting_closed apex)
    (extends_below_apex geo.left apex) disjoint cutoff
  obtain ⟨aLeft,aRight⟩ := near_apex_aim_between_supports kPos qPos yPos below left right
  have room := ObtuseNearEndpointJump.horizontal_reflecting_range geo.near near
  let hi := max (ms 2).startPoint.1 (ms 2).endPoint.1
  let delta := min eta (min ((q*H-a)/S) ((hi-a)/S))
  have δPos : 0<delta := lt_min positive (lt_min (div_pos (sub_pos.mpr aRight) sPos)
    (div_pos (sub_pos.mpr room.2) sPos))
  have center : x+S*(-x)=a := by
    change x+((H-y)/V)*(-x)=H*x/V
    field_simp [vPos.ne']
    dsimp [V]
    ring
  refine ⟨(a-x,H-y),(S,0),delta,δPos,?_,?_⟩
  · change (a-x)*0-(H-y)*S≠0
    exact (show (a-x)*0-(H-y)*S<0 by nlinarith only [mul_pos (sub_pos.mpr below) sPos]).ne
  · intro d span
    let c := a+S*d
    let r : Ray := ⟨(x,y),(c-x,H-y)⟩
    let v := aimedAtAxis x V d
    have shift : a<c := lt_add_of_pos_right a (mul_pos sPos span.1)
    have beforeSide : S*d<q*H-a := by
      have bound := span.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      simpa only [mul_comm] using (lt_div_iff₀ sPos).mp bound
    have beforeEnd : S*d<hi-a := by
      have bound := span.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      simpa only [mul_comm] using (lt_div_iff₀ sPos).mp bound
    have cRight : c<q*H := by dsimp [c]; linarith only [beforeSide]
    have cLow : min (ms 2).startPoint.1 (ms 2).endPoint.1≤c := room.1.le.trans shift.le
    have cHigh : c≤hi := by dsimp [c]; linarith only [beforeEnd]
    have present := (ObtuseCornerReduction.horizontal_closed geo.near c).mpr ⟨cLow,cHigh⟩
    obtain ⟨first,reflects⟩ := near_contact_at geo below left right (aLeft.trans shift)
      cRight present
    have aim : advance (a-x,H-y) (S,0) d=r.direction := by
      apply Prod.ext <;> dsimp [advance,r,c] <;> ring
    change EscapesWithReflectingTips ms ⟨r.origin,advance (a-x,H-y) (S,0) d⟩
    rw [aim]
    apply ObtuseDirectTipEscape.reflect_and_escape first
    have starts : advance v.origin v.direction S=(c,H) := by
      apply Prod.ext
      · change x+S*(d-x)=c
        dsimp [c]
        nlinarith only [center]
      · exact crop
    have state : afterHit r (ms 2) 1=rescale S ⟨advance v.origin v.direction S,v.direction⟩ := by
      rw [reflects]
      apply ray_eq starts.symm
      apply Prod.ext
      · change c-x=S*(d-x)
        have horizontal := congrArg Prod.fst starts
        change x+S*(d-x)=c at horizontal
        linarith only [horizontal]
      · change -(H-y)=S*(-V)
        linarith only [clock]
    rw [state]
    exact rescale_tip_escape sPos (descent d ⟨span.1,span.2.trans_le (min_le_left _ _)⟩)

/-- The outward two-reflection fan or one of the corner fans supplies
an escape interval without assuming any prescribed mirror lengths. -/
theorem open_fan_via_near_or_corner_cutoff {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : 0≤x) (yPos : 0<y) (below : y<H) (right : x<q*y)
    (apex : (0,0)∈(ms 0).reflectingSegment)
    (coverage : K≤2*H ∨ x≤k*(2*H-y))
    (cutoff : x≤ObtuseDirectApexRegion.sourceCutoff k q*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) := by
  classical
  by_contra noFan
  have near := near_interior_if_no_escape_fan geo kPos qPos wide xLo yPos below
    right coverage disjoint noFan
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) yPos).trans_le xLo
  exact noFan (open_fan_via_near_cutoff geo kPos qPos wide yPos below left right
    apex near cutoff (disjoint 0 1 (by decide)))

private theorem right_apex_fan_via_near_cutoff {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : x≤0) (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 1).reflectingSegment)
    (coverage : K≤2*H ∨ -x≤q*(2*H-y))
    (cutoff : -x≤ObtuseDirectApexRegion.sourceCutoff q k*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    EscapeFan ms (x,y) :=
  right_apex_fan_of_reflected_interior geo left right apex disjoint
    (fun mapped _ r corner apart => open_fan_via_near_or_corner_cutoff mapped qPos kPos
      (by nlinarith only [wide]) (neg_nonneg.mpr xLo) yPos below r corner coverage cutoff apart)

/-- At a right interior apex, the full unfolded cutoff yields an open
interval that works under either tip convention. -/
theorem common_interval_right_apex_via_near_cutoff {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (xLo : x≤0) (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (apex : (0,0)∈(ms 1).reflectingSegment)
    (coverage : K≤2*H ∨ -x≤q*(2*H-y))
    (cutoff : -x≤ObtuseDirectApexRegion.sourceCutoff q k*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) :=
  common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
    (right_apex_fan_via_near_cutoff geo kPos qPos wide xLo yPos below left right
      apex coverage cutoff disjoint)

/-- The full near-apex single-ray region for the steep-tilt layout
has a nonempty open interval under either tip convention. -/
theorem common_interval_near_apex_all_placements_of_cutoff {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (large : 35≤k) (qPos : 0<q) (qHi : q≤1)
    (wide : 1≤k*q) (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (nearApex : k*y≤q*(2*H-y))
    (nearCutoff : k*y≤ObtuseDirectApexRegion.sourceCutoff q k*(2*H-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  apply common_interval_near_apex_of_right_branch geo large qPos qHi wide yPos below left right
    nearApex disjoint
  intro rightApex xNeg
  have room : -x≤k*y := by linarith only [left]
  exact right_apex_fan_via_near_cutoff geo (by linarith only [large]) qPos wide xNeg.le
    yPos below left right rightApex (Or.inr (room.trans nearApex)) (room.trans nearCutoff) disjoint

#print axioms open_fan_via_near_cutoff
#print axioms common_interval_right_apex_via_near_cutoff
#print axioms common_interval_near_apex_all_placements_of_cutoff

#print axioms rescale_tip_first
#print axioms rescale_tip_follows

end OMA.S_mo_286155.ObtuseNearApexEscape
