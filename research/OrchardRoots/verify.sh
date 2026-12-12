#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
project=${FC_ROOT:-"$src/../../.oma/formal-conjectures"}
if [[ ! -f "$project/.lake/build/lib/lean/FormalConjectures/ErdosProblems/1069.olean" || ! -f "$project/.lake/build/lib/lean/FormalConjectures/ErdosProblems/101.olean" || ! -f "$project/.lake/build/lib/lean/FormalConjectures/GreensOpenProblems/69.olean" ]]; then
  printf '%s\n' "Set FC_ROOT to an absolute path to formal-conjectures with Erdős 101, Erdős 1069 and Green 69 built." >&2
  exit 2
fi
bin=${LEAN_BIN:-$(cd "$project" && lean --print-prefix)/bin}
export PATH="$bin:$PATH"
libs=("$project"/.lake/build/lib/lean "$project"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$PWD:$(IFS=:; echo "${libs[*]}")"
lean --version
python3 "$src/prepare.py"
check_module() {
  local name=$1
  shift
  if ! lean -j2 "$@" -o "$name.olean" "$name.lean" >"$name.build.log" 2>&1; then
    cat "$name.build.log"
    return 1
  fi
  cat "$name.build.log"
  if grep -Eq 'sorryAx|uses .sorry.|admit|nativeDecide|implementedBy' "$name.build.log"; then
    return 1
  fi
  leanchecker -v "${name//\//.}"
}
check_green() {
  check_module OMAReductions/R_Green69_green_69_R1
  check_module CaseTwo
  check_module OMAReductions/R_Green69_green_69_R5
  check_module Tripartite
  check_module Moments
}
check_erdos() {
  check_module OMAReductions/R_Erdos101_erdos_101_R1
  check_module OMAReductions/R_Erdos101_erdos_101_R1_H1_R1
  check_module ExternalSecants
  check_module AllFour
  check_module SzTrotter
}
cp "$src"/{Roots,RootTransfer,Both,FourCells,FewSecants,TwoMarks,Positions,IntervalCount,Polar,ConvexReduction,Triples,Pattern,Frame,Moments3,Ordered,CutBudget,AnchorBudget,Green,Cube,Transfer,Family,High,Joint,Products,Homothety,AffineGrowth,Overlap,RichMaps,MapIncidences,DualCuts,SecantBound,SecantTypes,ParallelCopies,TriangleLists,SharedDirections,DirectionBound,MarkedLifts,Spatial,Infinitesimal,AvoidCurve,MovingJoins,JoinTests,SpanSelection,Prepared,Linearization,DegreeOne,RayQuadrics,FactorPattern,Margin,RowRatio,DenseRows,DenseRatio,TwoRatios,Separate,AlignedCapture,Physical,WeakJoins,EnergyCapture,R5Bridge,Velocities,TranslateCubic,Abel,JoinSpeed,LineChart,TangentWeb,Constants,CubicWitness,Guide,EscapePair,CornerCover,ScalarEscape,FaceMotion,SquareCover,CoverCount,Diagrams,CubicFaces,SparseDrawn,Oblique,RegularFace,Regularize,Rotations,CollectFace,LocalRatio,Payload,ConicTests,ChoosePivots,PivotResponse,FramedRows,Endpoint,AnchorTable,RichBases,HighCubic,Remaining,PlaneRank,PlaneBezout,LinkCurve,CurveBoxes,RichSections,LinkMass,LinkSections,SmallSupport,LinkEnergy,TwoGuides,TwoCurves,ColorRoles,MirrorJoins,SingleSlot,AlignedCubic,AlignedSolution,OnlyPairing,LocalConic,LocalMotion,DistinctFrame,Specified,SharedCubic,ThreeRoots,ThreeSamples,AllCorners,CostActual,LocalFace,RareFace,SameTriples,FourRoot,Extension,Completion,SweepCost,SweepBands,SweepLoad,SweepBoxes,SweepPlane,SweepCore,SweepErdos,SweepScale,SweepMany,SweepActual,SweepFresh,SweepTogether,SweepLadder,BlockMass,BlockLog,BlockScale,WhitePair,UnitColumns,GramNull,GramBound,BlockBound,BlockRank,PinGeometry,PinRows,PinFrame,PinMotions,PinDegrees,GenericTuple,LiftMotions,TupleEquation,DenseEquations,Substitute,FiniteRule,MonotonePairs,Track,TwoClocks,StampCount,PencilOrder,PencilWindow,PencilPartition,Previous,HistoryCost,AngleBudget,AngularPrediction,SparseWords,GroundFans,SparseFans,OrderedPairs,Focal,RankGaps,Guarded,ZoneCost,TwoFailures,RobustPrediction,Supply,GlobalMask,ActualSupply,SecondUse,DisjointRoutes,ThreeMarks,AtRest,TwoFrames,SexticRatios,RatioNeighbors,ClearRows,ChooseFrame,ColumnSextic,SingularSextic,BothSextics,MobilePoints,MobileCurves,MobileCubic,MobileFour,ParametricLimit,FrozenMotion,TestList,PivotScalars,CoreBasis,PivotTransfer,PivotCover,CurveBlock,PivotBlocks,ScalarLock,PointList,OneReading,RankExceptions,RadialLoss,PassReading,EqualKernels,KernelCluster,SharedInput,TrimRegular,ReadingBlocks,RowElimination,RankLocus,ThreePositions,TrackQuadratic,TrackFrame,TrackLocus,BinaryCubic,AxisIntersections,OppositePencil,AxisCurve,CrossingPencils,PencilWeights,AxisRecords,PencilMass,StraightMatches,Reached,RoomRows,RoomCapture,SevenSlots,SlotAxis,UsableCapture,TwoReached,LayeredCapture,RealLayers,Placements,LayerPoints,PlacementTable,SevenPlacements,LargeLists,ListGrowth,MovedIncidences,SevenFlags,SixChoices,SignField,SimpleSigns,CloseCoefficients,ContinueRoot,LineAvoidance,FreshBasis,RationalMap,CloseBasis,FreshConstant,NoReturn,FiniteImages,IncidenceShape,ActualShift,LimitStatus,EscapeRules,AllRules,ShapeLines,ShapePlacement,EscapePlacement,FewUnlisted,SameCarrier,PropagateImages,ExactLists,CompleteList,PivotOnly,LitLines,RayProgress,SeedGain,FewSeeds,SeedControl,WholePlacements,PinnedDensity,RemoteLabels,ClearPencil,LocalControl,SharedControl,JoinBlocks,UniformRecovery,LinearRequests,DenseRecovery,TableTriangles,TableExtraction,TableIndices,TablePull,BalancedCell,ZoneSample,FanRectangle,CrossSubsample,NearbyMarks,ReadAcross,WindowCount,OppositeMarks,NeighborList,PencilColors,AngularEnds,PencilCover,PencilHulls,CrossingKeys,PencilCuts,CutDensity,ManyCuts,SignComparison,ThomOrder,TiltedSlices,SliceDerivatives,ProbeSwitch,ProbeExceptions,SourceRanks,CurveCuts,PatternDensity,SingleCurve,FiniteMenus,EarlierLines,LastRanks,MixedPast,MixedUniform,ComposePast,GapCount,SeparatedPast,ZoneWires,ZoneChain,ZoneMixed,ZoneActive,ZonePairs,ZoneSupport,ZoneLevel,ShallowWindows,ZoneChart,AllEarlier,ActiveReadings,ZoneMenu,EscapeCost,OneSideEscape,LinearEscape,PackCenters,EarlierBatches,PackCost,SupplyPacks,PencilClusters,PairBudget,ThinBatches,LocalGroups,ExpandSupport,Expansion,GrowStep,LastStep,AllRounds,PositiveInputs,StrongCell,PivotTail,RobustPencil,HalfWindow,CommonLines,ArmPairs,ManyConflicts,HiddenTargets,BothCosts,AllWindows,RegionRoutes,FirstExit,PathBlockers,SparseOrdering,WeakReach,ColorSegments,CompactColors,CutConnector,SegmentBound,TerminalPatches,PlanarReach,WireSigns,RegionPaths,TwoContainers,ReferenceTimes,BatchedPairs,CrossSection,StraddleCharge,PairCases,ZoneCorners,FirstVertex,ZoneSize,PencilSigns,SignDistance,BeltCatalog,PencilInterval,GroupCatalog,TicketCount,UnpaidGroups,WideWindow,UniformCost,UniformWindows,LevelSets,MovingCut,CrossingTimes,ClockBins,PrevCost,WalkBound,InsideBand,BandCell,NearTimes,LocalSlots,OneBlock,FewerWires,ZoneFamily,FanInterior,ShallowCatalog,ZoneList,BankHit,ReferenceZone,MarkWindow,Sight,EventPairs,EventBudget,EventBlocks,BlockMoments,NearDensity,PairTraffic,FlowSelection,VisiblePoints,LocalViews,Ceiling,ShortArcs,ShallowEnds,SmallSides,CommonSigns,RoofLines,RoofContacts,RoofChords,RoofBounds,RoofCuts,RoofQuantiles,RoofEnroll,RoofSeparation,RoofStrip,RoofChart,SignCell,CellLines,PatchStrip,PatchCost,PatchScale,TransverseRows,JoinCodes,JoinSight,JoinPairs,JoinPressure,SeparatedJoins,ClashingRows,RootedPatch,ManySeparated,AngularSample,LocalPencil,CrossTest,OrderSign,FacingTests,WatchPairs,PairNet,PointWitness,ShortGuard,GuardCharge,ManyGuards,LayerFee,Straying,Containment,AllObservations,StrongNeighborhood,AlmostEveryNeighbor,TrimOrder,LightKeys,BalanceVista,SignedBins,BinCollisions,FewOrdered,ContactOrder,OwnContact,PrivateViews,UniformView,ColorSamples,ColorWeights,TerminalRules,PenCost,DualSampling,WeightedSites,ContactStars,OrderedStars,StarEdges,StarQueue,StarBudget,WireGeodesic,TangentSides,JointEdges,CrossedEdges,CleanNeighbors,SimpleJumps,StarDrawing,SeparatedSites,VisibleCrowds,GrowingBudget,LargeRegions,NoSizeCondition,LostSigns,HiddenIntervals,LiftedPairs,OriginalVisibility,DenseCorners,CountFrames,RetainedPairs,LargeParts,FourRemoval,FourShadow,ReadFrame,SquareDensity,FaceRecords,FrameCharges,FiniteSquares,WindowSquares,RecordedLines,ShortListsOfPairs,RichFrames,AdjacentOrders,PairTaxes,UnblockedEdges,OppositeTax,TestedFrame,ManyTested,CleanEdges,ManyClean,PermuteSlots,AllCrossMarks,AllJoins,FullFrame,FullSelection,FrameVertices,FrameEdges,SixteenMarks,TriangleRatios,MenelausTest,SparseTransversals,DensePool,ThinTests,ExceptionalCenters,AllVetoes,CountVetoes,FewVetoes,LocalTransversals,SelectFrames,CloseThree,MissingVertex,SingleIncidence,OutsideTriple,TriangleEdges,NoOtherTriples,AllSpanned,NinetyJoins,FullDiagram,ManyDiagrams}.lean .
check_green &
pid=$!
check_erdos
wait "$pid"
strict_modules() {
  local mod
  for mod in "$@"; do
    check_module "$mod" -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true
  done
}
check_earlier() {
  check_module RootTransfer -DwarningAsError=true
  check_module Roots -DwarningAsError=true
  check_module Both -DwarningAsError=true
  check_module FourCells -DwarningAsError=true
  check_module FewSecants -DwarningAsError=true
  check_module TwoMarks -DwarningAsError=true
  check_module Positions -DwarningAsError=true
  check_module IntervalCount -DwarningAsError=true
  check_module Polar -DwarningAsError=true
  check_module ConvexReduction -DwarningAsError=true
  check_module Triples -DwarningAsError=true
  check_module Pattern -DwarningAsError=true
  check_module Frame -DwarningAsError=true
  check_module Moments3 -DwarningAsError=true
  check_module Ordered -DwarningAsError=true
  check_module CutBudget -DwarningAsError=true
  check_module AnchorBudget -DwarningAsError=true
  strict_modules Green Cube Transfer Family High Joint
}
check_geometry() {
  strict_modules Products Homothety AffineGrowth Overlap RichMaps MapIncidences DualCuts SecantBound SecantTypes ParallelCopies TriangleLists SharedDirections DirectionBound MarkedLifts Spatial
  strict_modules Infinitesimal AvoidCurve MovingJoins JoinTests SpanSelection Prepared Linearization DegreeOne RayQuadrics FactorPattern Margin RowRatio DenseRows DenseRatio TwoRatios Separate AlignedCapture
}
check_earlier &
pid=$!
check_geometry
wait "$pid"
strict_modules Physical WeakJoins EnergyCapture R5Bridge
strict_modules Velocities TranslateCubic Abel JoinSpeed LineChart TangentWeb Constants CubicWitness Guide EscapePair CornerCover ScalarEscape FaceMotion SquareCover CoverCount Diagrams CubicFaces SparseDrawn Oblique RegularFace Regularize Rotations CollectFace LocalRatio Payload ConicTests ChoosePivots PivotResponse FramedRows Endpoint AnchorTable RichBases HighCubic Remaining
strict_modules PlaneRank PlaneBezout LinkCurve CurveBoxes RichSections LinkMass LinkSections SmallSupport LinkEnergy TwoGuides TwoCurves ColorRoles MirrorJoins SingleSlot AlignedCubic AlignedSolution OnlyPairing
strict_modules LocalConic LocalMotion DistinctFrame Specified SharedCubic ThreeRoots ThreeSamples AllCorners CostActual LocalFace RareFace SameTriples FourRoot Extension Completion
strict_modules SweepCost SweepBands SweepLoad SweepBoxes SweepPlane SweepCore SweepErdos SweepScale SweepMany SweepActual SweepFresh SweepTogether SweepLadder
strict_modules BlockMass BlockLog BlockScale WhitePair UnitColumns GramNull GramBound BlockBound BlockRank PinGeometry PinRows PinFrame PinMotions PinDegrees GenericTuple LiftMotions TupleEquation DenseEquations
strict_modules Substitute FiniteRule MonotonePairs Track TwoClocks StampCount PencilOrder PencilWindow PencilPartition Previous HistoryCost AngleBudget AngularPrediction
strict_modules SparseWords GroundFans SparseFans OrderedPairs Focal RankGaps Guarded ZoneCost TwoFailures RobustPrediction Supply GlobalMask ActualSupply SecondUse DisjointRoutes ThreeMarks
strict_modules AtRest TwoFrames SexticRatios RatioNeighbors ClearRows ChooseFrame ColumnSextic SingularSextic BothSextics MobilePoints MobileCurves MobileCubic MobileFour
strict_modules ParametricLimit FrozenMotion TestList PivotScalars CoreBasis PivotTransfer PivotCover CurveBlock PivotBlocks ScalarLock PointList OneReading RankExceptions RadialLoss PassReading EqualKernels KernelCluster SharedInput TrimRegular ReadingBlocks
strict_modules RowElimination RankLocus ThreePositions TrackQuadratic TrackFrame TrackLocus BinaryCubic AxisIntersections OppositePencil AxisCurve CrossingPencils PencilWeights AxisRecords PencilMass StraightMatches Reached RoomRows RoomCapture SevenSlots SlotAxis UsableCapture TwoReached LayeredCapture RealLayers Placements LayerPoints PlacementTable SevenPlacements LargeLists ListGrowth MovedIncidences SevenFlags SixChoices
strict_modules SignField SimpleSigns CloseCoefficients ContinueRoot LineAvoidance FreshBasis RationalMap CloseBasis FreshConstant NoReturn FiniteImages IncidenceShape ActualShift LimitStatus EscapeRules AllRules ShapeLines ShapePlacement EscapePlacement FewUnlisted SameCarrier PropagateImages ExactLists CompleteList PivotOnly LitLines RayProgress SeedGain FewSeeds SeedControl WholePlacements PinnedDensity
strict_modules RemoteLabels ClearPencil LocalControl SharedControl JoinBlocks UniformRecovery LinearRequests DenseRecovery TableTriangles TableExtraction TableIndices TablePull BalancedCell ZoneSample FanRectangle CrossSubsample NearbyMarks ReadAcross WindowCount OppositeMarks NeighborList PencilColors AngularEnds PencilCover PencilHulls CrossingKeys PencilCuts CutDensity ManyCuts SignComparison ThomOrder TiltedSlices SliceDerivatives ProbeSwitch ProbeExceptions SourceRanks CurveCuts PatternDensity SingleCurve
strict_modules FiniteMenus EarlierLines LastRanks MixedPast MixedUniform ComposePast GapCount SeparatedPast ZoneWires ZoneChain ZoneMixed ZoneActive ZonePairs ZoneSupport ZoneLevel ShallowWindows ZoneChart AllEarlier ActiveReadings ZoneMenu EscapeCost OneSideEscape LinearEscape PackCenters EarlierBatches PackCost SupplyPacks PencilClusters PairBudget ThinBatches LocalGroups
strict_modules ExpandSupport Expansion GrowStep LastStep AllRounds PositiveInputs StrongCell PivotTail RobustPencil HalfWindow CommonLines ArmPairs ManyConflicts HiddenTargets BothCosts AllWindows RegionRoutes FirstExit PathBlockers SparseOrdering WeakReach ColorSegments CompactColors CutConnector SegmentBound TerminalPatches PlanarReach WireSigns RegionPaths TwoContainers ReferenceTimes BatchedPairs CrossSection StraddleCharge PairCases ZoneCorners FirstVertex ZoneSize PencilSigns SignDistance BeltCatalog PencilInterval GroupCatalog TicketCount UnpaidGroups WideWindow UniformCost UniformWindows
strict_modules LevelSets MovingCut CrossingTimes ClockBins PrevCost WalkBound InsideBand BandCell NearTimes LocalSlots OneBlock FewerWires ZoneFamily FanInterior ShallowCatalog ZoneList BankHit ReferenceZone MarkWindow Sight EventPairs EventBudget EventBlocks BlockMoments NearDensity PairTraffic FlowSelection VisiblePoints LocalViews Ceiling ShortArcs ShallowEnds SmallSides CommonSigns RoofLines RoofContacts RoofChords RoofBounds RoofCuts RoofQuantiles RoofEnroll RoofSeparation RoofStrip RoofChart SignCell CellLines PatchStrip PatchCost PatchScale TransverseRows JoinCodes JoinSight JoinPairs JoinPressure SeparatedJoins ClashingRows RootedPatch ManySeparated AngularSample
strict_modules LocalPencil CrossTest OrderSign FacingTests WatchPairs PairNet PointWitness ShortGuard GuardCharge ManyGuards LayerFee Straying Containment AllObservations StrongNeighborhood AlmostEveryNeighbor TrimOrder LightKeys BalanceVista SignedBins BinCollisions FewOrdered ContactOrder OwnContact PrivateViews UniformView ColorSamples ColorWeights TerminalRules PenCost DualSampling WeightedSites ContactStars OrderedStars StarEdges StarQueue StarBudget WireGeodesic TangentSides JointEdges CrossedEdges CleanNeighbors SimpleJumps StarDrawing SeparatedSites VisibleCrowds GrowingBudget LargeRegions NoSizeCondition LostSigns HiddenIntervals LiftedPairs OriginalVisibility
strict_modules DenseCorners CountFrames RetainedPairs LargeParts FourRemoval FourShadow ReadFrame SquareDensity FaceRecords FrameCharges FiniteSquares WindowSquares RecordedLines ShortListsOfPairs RichFrames AdjacentOrders PairTaxes UnblockedEdges OppositeTax TestedFrame ManyTested CleanEdges ManyClean PermuteSlots AllCrossMarks AllJoins FullFrame FullSelection FrameVertices FrameEdges SixteenMarks TriangleRatios MenelausTest SparseTransversals DensePool ThinTests ExceptionalCenters AllVetoes CountVetoes FewVetoes LocalTransversals SelectFrames CloseThree MissingVertex SingleIncidence OutsideTriple TriangleEdges NoOtherTriples AllSpanned NinetyJoins FullDiagram ManyDiagrams
printf 'Verified 10 upstream modules and 565 local modules. The original questions remain open in these files.\n'
