import ObtuseCapTerminalProjection
import CapSliceDiagnostics

namespace OMA.S_mo_286155.ObtuseJointLaunchProjection

open MirrorSlopeCells (Affine)
open ObtuseCapTerminalProjection ObtuseUnfoldedLandingWindows
open MirrorWordUnfold TrapezoidBase ObtuseReturnBranchDomain ObtuseFiniteAngularSurvival

/-- Endpoints of an unfolded segment, a minimum flight time, and
the endpoint orientation in the slope cell being evaluated. -/
structure Target where
  first : Point
  last : Point
  minimumDrop : ℝ
  reverse : Bool

noncomputable def verticalParameters (H : ℝ) (target : Target) : Point :=
  clip (0,1) ((drop H target.first target.last).sub ⟨target.minimumDrop,0⟩)

theorem vertical_parameters_iff (H : ℝ) (target : Target) (t : ℝ) :
    t∈Set.Icc (verticalParameters H target).1 (verticalParameters H target).2 ↔
      t∈Set.Icc (0:ℝ) 1 ∧ target.minimumDrop≤(drop H target.first target.last).eval t := by
  have evalEquality : ((drop H target.first target.last).sub ⟨target.minimumDrop,0⟩).eval t=
      (drop H target.first target.last).eval t-target.minimumDrop := by
    dsimp [Affine.eval,Affine.sub]
    ring
  simp only [verticalParameters,Set.mem_Icc,clip_iff,evalEquality,sub_nonneg]

/-- The horizontal coordinate where a ray of slope `u` must start
to pass through the chosen segment parameter. -/
noncomputable def launchCoordinate (H : ℝ) (target : Target) (t : ℝ) : Affine :=
  ⟨(offset 0 target.first target.last).eval t,-(drop H target.first target.last).eval t⟩

private theorem launch_coordinate_eval (H : ℝ) (target : Target) (t u x : ℝ) :
    (launchCoordinate H target t).eval u-x=
      (offset x target.first target.last).eval t-u*(drop H target.first target.last).eval t := by
  dsimp [launchCoordinate,Affine.eval,offset]
  ring

noncomputable def sourceBounds (H : ℝ) (target : Target) : Affine × Affine :=
  let p := verticalParameters H target
  let a := launchCoordinate H target p.1
  let b := launchCoordinate H target p.2
  if target.reverse then (b,a) else (a,b)

private theorem source_bounds_eq_min_max (H : ℝ) (target : Target) {u : ℝ}
    (orientation : (sourceBounds H target).1.eval u≤(sourceBounds H target).2.eval u) :
    let p := verticalParameters H target
    let a := (launchCoordinate H target p.1).eval u
    let b := (launchCoordinate H target p.2).eval u
    ((sourceBounds H target).1.eval u,(sourceBounds H target).2.eval u)=(min a b,max a b) := by
  intro p a b
  by_cases reversed : target.reverse=true
  · have order : b≤a := by simpa only [sourceBounds,if_pos reversed] using orientation
    simp only [sourceBounds,if_pos reversed]
    change (b,a)=(min a b,max a b)
    rw [min_eq_right order,max_eq_left order]
  · have order : a≤b := by simpa only [sourceBounds,if_neg reversed] using orientation
    simp only [sourceBounds,if_neg reversed]
    change (a,b)=(min a b,max a b)
    rw [min_eq_left order,max_eq_right order]

/-- The two clipped endpoints give exactly the possible starting
positions at a fixed slope. -/
theorem source_bounds_iff (H : ℝ) (target : Target) {u x : ℝ}
    (nonempty : (verticalParameters H target).1≤(verticalParameters H target).2)
    (orientation : (sourceBounds H target).1.eval u≤(sourceBounds H target).2.eval u) :
    x∈Set.Icc ((sourceBounds H target).1.eval u) ((sourceBounds H target).2.eval u) ↔
      ∃ t∈Set.Icc (0:ℝ) 1, target.minimumDrop≤(drop H target.first target.last).eval t ∧
        (offset x target.first target.last).eval t=u*(drop H target.first target.last).eval t := by
  let p := verticalParameters H target
  let f (t : ℝ) := (launchCoordinate H target t).eval u
  have range := source_bounds_eq_min_max H target orientation
  change ((sourceBounds H target).1.eval u,(sourceBounds H target).2.eval u)=
    (min (f p.1) (f p.2),max (f p.1) (f p.2)) at range
  have lower : (sourceBounds H target).1.eval u=min (f p.1) (f p.2) := congrArg Prod.fst range
  have upper : (sourceBounds H target).2.eval u=max (f p.1) (f p.2) := congrArg Prod.snd range
  rw [lower,upper]
  let X : Affine := ⟨f 0,f 1-f 0⟩
  have evalX (t : ℝ) : X.eval t=f t := by
    dsimp [X,f,launchCoordinate,offset,drop,Affine.eval]
    ring
  constructor
  · intro inside
    have continuous : Continuous f := by dsimp [f,launchCoordinate,offset,drop,Affine.eval]; fun_prop
    have onRange : x∈Set.uIcc (f p.1) (f p.2) := inside
    obtain ⟨t,member,position⟩ := intermediate_value_uIcc continuous.continuousOn onRange
    have atParameter : t∈Set.Icc p.1 p.2 := by
      rw [Set.uIcc_of_le (show p.1≤p.2 from nonempty)] at member
      exact member
    obtain ⟨parameter,margin⟩ := (vertical_parameters_iff H target t).mp atParameter
    refine ⟨t,parameter,margin,?_⟩
    have same := launch_coordinate_eval H target t u x
    change f t-x=_ at same
    linarith only [position,same]
  · rintro ⟨t,parameter,margin,aim⟩
    have inside := (vertical_parameters_iff H target t).mpr ⟨parameter,margin⟩
    have same := launch_coordinate_eval H target t u x
    have position : f t=x := by change f t-x=_ at same; linarith only [same,aim]
    have lo := affine_lower_bound_between X inside.1 inside.2
      (d:=min (f p.1) (f p.2))
      (by rw [evalX]; exact min_le_left _ _) (by rw [evalX]; exact min_le_right _ _)
    have evalNeg (t : ℝ) : (X.scale (-1)).eval t= -f t := by
      rw [←evalX t]
      dsimp [Affine.scale,Affine.eval]
      ring
    have hi := affine_lower_bound_between (X.scale (-1)) inside.1 inside.2
      (d:= -max (f p.1) (f p.2))
      (by rw [evalNeg]; exact neg_le_neg (le_max_left _ _))
      (by rw [evalNeg]; exact neg_le_neg (le_max_right _ _))
    rw [evalX,position] at lo
    rw [evalNeg,position] at hi
    exact ⟨lo,neg_le_neg_iff.mp hi⟩

/-- An endpoint order can be verified just at the two slope
boundaries because the difference is affine. -/
theorem orientation_through_cell (H : ℝ) (target : Target) {lo hi u : ℝ}
    (inside : u∈Set.Icc lo hi)
    (atLo : (sourceBounds H target).1.eval lo≤(sourceBounds H target).2.eval lo)
    (atHi : (sourceBounds H target).1.eval hi≤(sourceBounds H target).2.eval hi) :
    (sourceBounds H target).1.eval u≤(sourceBounds H target).2.eval u := by
  let lower := (sourceBounds H target).1
  let upper := (sourceBounds H target).2
  have difference (v : ℝ) : (upper.sub lower).eval v=upper.eval v-lower.eval v := by
    dsimp [Affine.sub,Affine.eval]
    ring
  have within := affine_lower_bound_between (upper.sub lower) inside.1 inside.2
    (d:=0) (by rw [difference]; exact sub_nonneg.mpr atLo)
    (by rw [difference]; exact sub_nonneg.mpr atHi)
  rw [difference] at within
  exact sub_nonneg.mp within

private noncomputable def clipAll (bounds : Point) (constraints : List Affine) : Point :=
  constraints.foldl clip bounds

private theorem clip_all_iff (bounds : Point) (constraints : List Affine) (u : ℝ) :
    u∈Set.Icc (clipAll bounds constraints).1 (clipAll bounds constraints).2 ↔
      u∈Set.Icc bounds.1 bounds.2 ∧ ∀ f∈constraints, 0≤f.eval u := by
  induction constraints generalizing bounds with
  | nil => simp [clipAll]
  | cons f rest ih =>
    change u∈Set.Icc (clipAll (clip bounds f) rest).1 (clipAll (clip bounds f) rest).2 ↔ _
    rw [ih]
    simp only [Set.mem_Icc,clip_iff,List.forall_mem_cons]
    tauto

private noncomputable def lowerBounds (H : ℝ) (start : Point) (targets : List Target) : List Affine :=
  ⟨start.1,0⟩::targets.map (fun target => (sourceBounds H target).1)

private noncomputable def upperBounds (H : ℝ) (start : Point) (targets : List Target) : List Affine :=
  ⟨start.2,0⟩::targets.map (fun target => (sourceBounds H target).2)

/-- Every lower position bound must be at most every upper position
bound. Once the endpoint orientations are fixed, all these tests
are affine inequalities in the slope. -/
noncomputable def jointSlopeInterval (H : ℝ) (start slopes : Point) (targets : List Target) : Point :=
  if ∀ target∈targets, (verticalParameters H target).1≤(verticalParameters H target).2 then
    clipAll slopes ((lowerBounds H start targets).flatMap fun lo =>
      (upperBounds H start targets).map fun hi => hi.sub lo)
  else (1,0)

private theorem pairwise_constraints_iff (lows highs : List Affine) (slopes : Point) (u : ℝ) :
    let clipped := clipAll slopes (lows.flatMap fun lo => highs.map fun hi => hi.sub lo)
    u∈Set.Icc clipped.1 clipped.2 ↔ u∈Set.Icc slopes.1 slopes.2 ∧
      ∀ lo∈lows, ∀ hi∈highs, lo.eval u≤hi.eval u := by
  intro clipped
  have evalDifference (lo hi : Affine) : (hi.sub lo).eval u=hi.eval u-lo.eval u := by
    dsimp [Affine.sub,Affine.eval]
    ring
  rw [clip_all_iff]
  constructor
  · rintro ⟨inBand,tests⟩
    refine ⟨inBand,fun lo listedLo hi listedHi => ?_⟩
    have test := tests (hi.sub lo) (List.mem_flatMap.mpr
      ⟨lo,listedLo,List.mem_map.mpr ⟨hi,listedHi,rfl⟩⟩)
    rwa [evalDifference,sub_nonneg] at test
  · rintro ⟨inBand,tests⟩
    refine ⟨inBand,fun f member => ?_⟩
    obtain ⟨lo,listedLo,listed⟩ := List.mem_flatMap.mp member
    obtain ⟨hi,listedHi,rfl⟩ := List.mem_map.mp listed
    rw [evalDifference,sub_nonneg]
    exact tests lo listedLo hi listedHi

/-- Exact elimination of the common starting point from a finite
list of unfolded target segments on a fixed slope cell. -/
theorem joint_slope_interval_iff (H : ℝ) (start slopes : Point) (targets : List Target) {u : ℝ}
    (orientation : ∀ g∈targets, ∀ v∈Set.Icc slopes.1 slopes.2,
      (sourceBounds H g).1.eval v≤(sourceBounds H g).2.eval v) :
    let I := jointSlopeInterval H start slopes targets
    u∈Set.Icc I.1 I.2 ↔ u∈Set.Icc slopes.1 slopes.2 ∧
      ∃ x∈Set.Icc start.1 start.2, ∀ g∈targets, ∃ t∈Set.Icc (0:ℝ) 1,
        g.minimumDrop≤(drop H g.first g.last).eval t ∧
        (offset x g.first g.last).eval t=u*(drop H g.first g.last).eval t := by
  classical
  intro I
  by_cases nonempty : ∀ g∈targets, (verticalParameters H g).1≤(verticalParameters H g).2
  · change u∈Set.Icc (jointSlopeInterval H start slopes targets).1
      (jointSlopeInterval H start slopes targets).2 ↔ _
    simp only [jointSlopeInterval,if_pos nonempty,pairwise_constraints_iff]
    let lows := lowerBounds H start targets
    let highs := upperBounds H start targets
    constructor
    · rintro ⟨within,all⟩
      let values := (lows.map fun f => f.eval u).toFinset
      have initial : start.1∈values := by simp [values,lows,lowerBounds,Affine.eval]
      let x := values.max' ⟨_,initial⟩
      have below (f : Affine) (member : f∈lows) : f.eval u≤x := by
        have inValues : f.eval u∈values := List.mem_toFinset.mpr (List.mem_map_of_mem member)
        exact Finset.le_max' values _ inValues
      have above (f : Affine) (member : f∈highs) : x≤f.eval u := by
        have found : x∈values := Finset.max'_mem _ _
        obtain ⟨lo,listed,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp found)
        exact eq ▸ all lo listed f member
      have startLow : start.1≤x := Finset.le_max' _ _ initial
      have startHigh : x≤start.2 := by
        simpa only [Affine.eval,zero_mul,add_zero] using above ⟨start.2,0⟩ (by simp [highs,upperBounds])
      refine ⟨within,x,⟨startLow,startHigh⟩,fun g listed => ?_⟩
      exact (source_bounds_iff H g (nonempty g listed) (orientation g listed u within)).mp
        ⟨below _ (List.mem_cons_of_mem _ (List.mem_map_of_mem listed)),
          above _ (List.mem_cons_of_mem _ (List.mem_map_of_mem listed))⟩
    · rintro ⟨within,x,atStart,all⟩
      have lower (lo : Affine) (listed : lo∈lows) : lo.eval u≤x := by
        rcases List.mem_cons.mp listed with rfl | fromTarget
        · simpa [Affine.eval] using atStart.1
        · obtain ⟨g,member,rfl⟩ := List.mem_map.mp fromTarget
          exact ((source_bounds_iff H g (nonempty g member) (orientation g member u within)).mpr
            (all g member)).1
      have upper (hi : Affine) (listed : hi∈highs) : x≤hi.eval u := by
        rcases List.mem_cons.mp listed with rfl | fromTarget
        · simpa [Affine.eval] using atStart.2
        · obtain ⟨g,member,rfl⟩ := List.mem_map.mp fromTarget
          exact ((source_bounds_iff H g (nonempty g member) (orientation g member u within)).mpr
            (all g member)).2
      exact ⟨within,fun lo a hi b => (lower lo a).trans (upper hi b)⟩
  · constructor
    · intro e
      have excluded : u∉Set.Icc (1:ℝ) 0 := by
        intro member
        linarith only [member.1,member.2]
      have impossible : u∈Set.Icc (1:ℝ) 0 := by
        change u∈Set.Icc (jointSlopeInterval H start slopes targets).1
          (jointSlopeInterval H start slopes targets).2 at e
        rw [jointSlopeInterval,if_neg nonempty] at e
        exact e
      exact (excluded impossible).elim
    · rintro ⟨_,x,_,witness⟩
      exfalso
      apply nonempty
      intro g member
      obtain ⟨t,parameter,dropBound,_⟩ := witness g member
      have fits := (vertical_parameters_iff H g t).mpr ⟨parameter,dropBound⟩
      exact fits.1.trans fits.2

#print axioms joint_slope_interval_iff


/-- A nonempty reflection prefix, recorded by its last reflection. -/
structure PrefixTarget (n : ℕ) where
  before : List (Fin n)
  mirror : Fin n
  reverse : Bool

def PrefixTarget.word {n : ℕ} (target : PrefixTarget n) : List (Fin n) :=
  target.before++[target.mirror]

noncomputable def unfoldTarget {n : ℕ} (ms : Fin n → Mirror) (δ M : ℝ) (cut : PrefixTarget n) : Target :=
  let w := cut.word.map ms
  ⟨wordPoint w (ms cut.mirror).startPoint,wordPoint w (ms cut.mirror).endPoint,
    (cut.word.length:ℝ)*dropPerHit δ M,cut.reverse⟩

noncomputable def capStartBounds (m : Mirror) : Point :=
  (min m.startPoint.1 m.endPoint.1,max m.startPoint.1 m.endPoint.1)

/-- All specified prefixes of one physical reflection word share the
same launch point. The joint interval can therefore discard the word
even if every prefix passes its separate angular test. -/
theorem physical_word_in_joint_projection {n : ℕ} {ms : Fin n → Mirror} {δ M : ℝ}
    (nonneg : 0≤δ)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (Mnonneg : 0≤M) {cap : Fin n} {H u J : ℝ} {w : List (Fin n)} {b : Ray}
    (flat : base (ms cap) H) (uBound : |u|≤M) (band : Point)
    (inside : u∈Set.Icc band.1 band.2) (prefixes : List (PrefixTarget n))
    (before : ∀ cut∈prefixes, ∃ suffix, w=cut.word++suffix)
    (orientation : ∀ cut∈prefixes,
      let bounds := sourceBounds H (unfoldTarget ms δ M cut)
      bounds.1.eval band.1≤bounds.2.eval band.1 ∧ bounds.1.eval band.2≤bounds.2.eval band.2)
    (initial : (downwardRay H u J).origin∈(ms cap).closedSegment)
    (path : Follows ms w (downwardRay H u J) b) :
    let I := jointSlopeInterval H (capStartBounds (ms cap)) band (prefixes.map (unfoldTarget ms δ M))
    u∈Set.Icc I.1 I.2 := by
  have orders (g : Target) (member : g∈prefixes.map (unfoldTarget ms δ M)) (v : ℝ)
      (within : v∈Set.Icc band.1 band.2) :
      (sourceBounds H g).1.eval v≤(sourceBounds H g).2.eval v := by
    obtain ⟨cut,listed,rfl⟩ := List.mem_map.mp member
    exact orientation_through_cell _ _ within (orientation cut listed).1 (orientation cut listed).2
  apply (joint_slope_interval_iff H _ band _ orders).mpr
  refine ⟨inside,J-H*u,(ObtuseCornerReduction.horizontal_closed flat _).mp initial,?_⟩
  intro g member
  obtain ⟨cut,listed,rfl⟩ := List.mem_map.mp member
  obtain ⟨suffix,shape⟩ := before cut listed
  rw [shape] at path
  obtain ⟨last,head,_⟩ := ObtuseHorizontalAlignment.split_trace path
  have onLast : last.origin∈(ms cut.mirror).closedSegment := by
    obtain ⟨r,_,hit⟩ := ObtuseHorizontalAlignment.split_trace head
    cases hit with
    | hit first tail =>
      cases tail
      exact (MirrorTipConventions.closed_contact_of_hit first.1).2.1
  exact physical_prefix_terminal_coordinates nonneg gap Mnonneg uBound initial head onLast

/-- An exhausted joint-prefix catalogue gives a finite angular gap.
Each list entry can use whichever prefixes are needed to reject its
word at the proposed slope. -/
theorem finite_gap_from_joint_prefix_catalogue {n : ℕ} {ms : Fin n → Mirror} {δ M : ℝ}
    (nonneg : 0≤δ)
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    (Mnonneg : 0≤M) {cap : Fin n} {H u : ℝ} {depth : ℕ}
    (flat : base (ms cap) H) (band : Point) (inside : u∈Set.Ioo band.1 band.2)
    (bounded : ∀ v∈Set.Ioo band.1 band.2, |v|≤M)
    (entries : List (List (Fin n) × List (PrefixTarget n)))
    (complete : ∀ v∈Set.Ioo band.1 band.2, ∀ J w b, w.length=depth →
      (downwardRay H v J).origin∈(ms cap).closedSegment →
      Follows ms w (downwardRay H v J) b → ∃ cuts, (w,cuts)∈entries)
    (valid : ∀ entry∈entries, ∀ cut∈entry.2, ∃ suffix, entry.1=cut.word++suffix)
    (orientation : ∀ entry∈entries, ∀ cut∈entry.2,
      let bounds := sourceBounds H (unfoldTarget ms δ M cut)
      bounds.1.eval band.1≤bounds.2.eval band.1 ∧ bounds.1.eval band.2≤bounds.2.eval band.2)
    (rejects : ∀ entry∈entries,
      let I := jointSlopeInterval H (capStartBounds (ms cap)) band (entry.2.map (unfoldTarget ms δ M))
      u∉Set.Icc I.1 I.2) :
    u∉closure (downwardPrefixSlopes ms (ms cap) H depth) := by
  classical
  let projected (entry : List (Fin n) × List (PrefixTarget n)) :=
    jointSlopeInterval H (capStartBounds (ms cap)) band (entry.2.map (unfoldTarget ms δ M))
  let cover := ⋃ entry∈entries.toFinset, Set.Icc (projected entry).1 (projected entry).2
  have closed : IsClosed cover := isClosed_biUnion_finset fun _ _ => isClosed_Icc
  have includes : Set.Ioo band.1 band.2 ∩ downwardPrefixSlopes ms (ms cap) H depth ⊆ cover := by
    rintro v ⟨within,J,initial,w,b,length,path⟩
    obtain ⟨cuts,listed⟩ := complete v within J w b length initial path
    have fits := physical_word_in_joint_projection nonneg gap Mnonneg flat (bounded v within)
      band ⟨within.1.le,within.2.le⟩ cuts (valid _ listed) (orientation _ listed) initial path
    exact Set.mem_biUnion (List.mem_toFinset.mpr listed) fits
  intro closureMember
  have member := closure_minimal includes closed (isOpen_Ioo.inter_closure ⟨inside,closureMember⟩)
  obtain ⟨entry,listed,atEntry⟩ := Set.mem_iUnion₂.mp member
  exact rejects entry (List.mem_toFinset.mp listed) atEntry

/-- Both targets separately admit every slope in the band. Sharing
the same start requires slope at least three fifths, outside the band. -/
theorem joint_projection_strictly_improves_example :
    let band : Point := (-1/10,1/10)
    let start : Point := (0,1)
    let first : Target := ⟨(0,0),(1/5,0),1,false⟩
    let second : Target := ⟨(4/5,-1),(1,-1),1,false⟩
    terminalSlopeInterval 1 1 start band first.first first.last=band ∧
      terminalSlopeInterval 1 1 start band second.first second.last=band ∧
      jointSlopeInterval 1 start band [first,second]=(3/5,1/10) := by
  norm_num [jointSlopeInterval,verticalParameters,lowerBounds,upperBounds,sourceBounds,
    launchCoordinate,clipAll,terminalSlopeInterval,terminalParameters,clip,drop,offset,
    Affine.sub,Affine.scale,Affine.eval]

private noncomputable def diagnosticMirrors (i : Fin 4) : Mirror :=
  (CapSliceDiagnostics.layout i).real

private def diagnosticLeft : PrefixTarget 4 := ⟨[],0,true⟩
private def diagnosticRight : PrefixTarget 4 := ⟨[0],1,false⟩

private theorem diagnosticLeft_endpoints :
    unfoldTarget diagnosticMirrors 0 1 diagnosticLeft=⟨(0,0),(-72,8),0,true⟩ := by
  norm_num [unfoldTarget,diagnosticLeft,PrefixTarget.word,diagnosticMirrors,CapSliceDiagnostics.layout,
    ObtuseRationalEscapeChecks.QMirror.real,ReflectingBranchCertificate.point,wordPoint,
    ObtuseTwoGlue.image,RaySegmentTest.toward,advance,reflected,Mirror.tangent,dot,dropPerHit]

private theorem diagnosticRight_endpoints :
    unfoldTarget diagnosticMirrors 0 1 diagnosticRight=
      ⟨(311/1640,-14/205),(2488/41,-896/41),0,false⟩ := by
  norm_num [unfoldTarget,diagnosticRight,PrefixTarget.word,diagnosticMirrors,CapSliceDiagnostics.layout,
    ObtuseRationalEscapeChecks.QMirror.real,ReflectingBranchCertificate.point,wordPoint,
    ObtuseTwoGlue.image,RaySegmentTest.toward,advance,reflected,Mirror.tangent,dot,dropPerHit]

/-- In the near-closed rational layout, no downward ray in the given
slope band from the near horizontal segment can reflect on the left
tilt and then the right tilt as its first two reflections. -/
theorem diagnostic_near_cap_excludes_left_right_word {u J : ℝ} {b : Ray}
    (angle : u∈Set.Icc (-1/10:ℝ) (1/10))
    (initial : (downwardRay 1 u J).origin∈(diagnosticMirrors 2).closedSegment) :
    ¬Follows diagnosticMirrors [0,1] (downwardRay 1 u J) b := by
  intro path
  have flat : base (diagnosticMirrors 2) 1 := by
    norm_num [base,diagnosticMirrors,CapSliceDiagnostics.layout,ObtuseRationalEscapeChecks.QMirror.real,
      ReflectingBranchCertificate.point]
  have uBound : |u|≤(1:ℝ) := abs_le.mpr
    ⟨by linarith only [angle.1],by linarith only [angle.2]⟩
  have prefixes (cut : PrefixTarget 4) (member : cut∈[diagnosticLeft,diagnosticRight]) :
      ∃ suffix, [0,1]=cut.word++suffix := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨[1],rfl⟩
    · exact ⟨[],rfl⟩
  have orientation (cut : PrefixTarget 4) (member : cut∈[diagnosticLeft,diagnosticRight]) :
      let bounds := sourceBounds 1 (unfoldTarget diagnosticMirrors 0 1 cut)
      bounds.1.eval (-1/10)≤bounds.2.eval (-1/10) ∧ bounds.1.eval (1/10)≤bounds.2.eval (1/10) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl
    · rw [diagnosticLeft_endpoints]
      norm_num [sourceBounds,verticalParameters,launchCoordinate,clip,drop,offset,Affine.sub,Affine.eval]
    · rw [diagnosticRight_endpoints]
      norm_num [sourceBounds,verticalParameters,launchCoordinate,clip,drop,offset,Affine.sub,Affine.eval]
  have membership := physical_word_in_joint_projection (δ:=0) le_rfl
    (by intro i j different p onI q onJ; exact add_nonneg (abs_nonneg _) (abs_nonneg _))
    (by norm_num : (0:ℝ)≤1) flat uBound (-1/10,1/10) angle
    [diagnosticLeft,diagnosticRight] prefixes orientation initial path
  have projected :
      jointSlopeInterval 1 (capStartBounds (diagnosticMirrors 2)) (-1/10,1/10)
        ([diagnosticLeft,diagnosticRight].map (unfoldTarget diagnosticMirrors 0 1))=(311/112,1/10) := by
    simp only [List.map_cons,List.map_nil,diagnosticLeft_endpoints,diagnosticRight_endpoints]
    norm_num [jointSlopeInterval,verticalParameters,lowerBounds,upperBounds,sourceBounds,launchCoordinate,
      clipAll,clip,drop,offset,Affine.sub,Affine.eval,capStartBounds,diagnosticMirrors,CapSliceDiagnostics.layout,
      ObtuseRationalEscapeChecks.QMirror.real,ReflectingBranchCertificate.point]
  rw [projected] at membership
  linarith only [membership.1,membership.2]

#print axioms diagnostic_near_cap_excludes_left_right_word
#print axioms joint_projection_strictly_improves_example
#print axioms physical_word_in_joint_projection
#print axioms finite_gap_from_joint_prefix_catalogue

end OMA.S_mo_286155.ObtuseJointLaunchProjection
