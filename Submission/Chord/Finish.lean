/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Chord.Fan
import Submission.Chord.Axes
import Submission.Chord.Strong

theorem Boost.Chord.all_chord : Boost.Chord.Strong :=
  Boost.Chord.strong (Boost.Chord.fan Boost.Chord.axes)

#print axioms Boost.Chord.all_chord
