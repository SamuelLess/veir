// RUN: veir-opt %s -p=linalg-puddle | filecheck %s
// RUN: veir-opt %s -p=linalg-puddle --print-op-generic | veir-opt > /dev/null

// A `linalg.generic` with one input and one init, whose indexing maps are the
// same permutation, whose body only yields the block argument of its input, and
// whose input has the type of its result, is replaced by its input (upstream
// MLIR's `EraseIdentityLinalgOp`). Unlike in upstream, the input must have the
// type of the result, as VeIR has no `tensor.cast`. The rewritten generic is
// kept without uses, as the rewriter cannot erase operations with regions
// (`Pattern.compileKeepOp`).

"builtin.module"() ({

// CHECK-LABEL: func.func @identity
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<4x8xi32>, %[[B:[^:]+]]: tensor<4x8xi32>)
// CHECK:         "func.return"(%[[A]])
"func.func"() <{function_type = (tensor<4x8xi32>, tensor<4x8xi32>) -> tensor<4x8xi32>, sym_name = "identity"}> ({
^bb0(%a: tensor<4x8xi32>, %b: tensor<4x8xi32>):
  %0 = "linalg.generic"(%a, %b) <{indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%in) : (i32) -> ()
  }) : (tensor<4x8xi32>, tensor<4x8xi32>) -> tensor<4x8xi32>
  "func.return"(%0) : (tensor<4x8xi32>) -> ()
}) : () -> ()

// The init can be any tensor of the type of the result.
// CHECK-LABEL: func.func @identity_empty_init
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<4xf32>)
// CHECK:         "func.return"(%[[A]])
"func.func"() <{function_type = (tensor<4xf32>) -> tensor<4xf32>, sym_name = "identity_empty_init"}> ({
^bb0(%a: tensor<4xf32>):
  %init = "tensor.empty"() : () -> tensor<4xf32>
  %0 = "linalg.generic"(%a, %init) <{indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: f32, %out: f32):
    "linalg.yield"(%in) : (f32) -> ()
  }) : (tensor<4xf32>, tensor<4xf32>) -> tensor<4xf32>
  "func.return"(%0) : (tensor<4xf32>) -> ()
}) : () -> ()

// The maps need not be the identity, as long as they are the same permutation.
// CHECK-LABEL: func.func @same_permutation
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<3x5xi32>, %[[B:[^:]+]]: tensor<3x5xi32>)
// CHECK:         "func.return"(%[[A]])
"func.func"() <{function_type = (tensor<3x5xi32>, tensor<3x5xi32>) -> tensor<3x5xi32>, sym_name = "same_permutation"}> ({
^bb0(%a: tensor<3x5xi32>, %b: tensor<3x5xi32>):
  %0 = "linalg.generic"(%a, %b) <{indexing_maps = [affine_map<(d0, d1) -> (d1, d0)>, affine_map<(d0, d1) -> (d1, d0)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%in) : (i32) -> ()
  }) : (tensor<3x5xi32>, tensor<3x5xi32>) -> tensor<3x5xi32>
  "func.return"(%0) : (tensor<3x5xi32>) -> ()
}) : () -> ()

// A rank-0 tensor, with the empty permutation.
// CHECK-LABEL: func.func @rank0
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<i32>, %[[B:[^:]+]]: tensor<i32>)
// CHECK:         "func.return"(%[[A]])
"func.func"() <{function_type = (tensor<i32>, tensor<i32>) -> tensor<i32>, sym_name = "rank0"}> ({
^bb0(%a: tensor<i32>, %b: tensor<i32>):
  %0 = "linalg.generic"(%a, %b) <{indexing_maps = [affine_map<() -> ()>, affine_map<() -> ()>], iterator_types = [], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%in) : (i32) -> ()
  }) : (tensor<i32>, tensor<i32>) -> tensor<i32>
  "func.return"(%0) : (tensor<i32>) -> ()
}) : () -> ()

// Chained identity generics all forward the first input.
// CHECK-LABEL: func.func @chain
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<4xf32>, %[[B:[^:]+]]: tensor<4xf32>)
// CHECK:         "func.return"(%[[A]])
"func.func"() <{function_type = (tensor<4xf32>, tensor<4xf32>) -> tensor<4xf32>, sym_name = "chain"}> ({
^bb0(%a: tensor<4xf32>, %b: tensor<4xf32>):
  %0 = "linalg.generic"(%a, %b) <{indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: f32, %out: f32):
    "linalg.yield"(%in) : (f32) -> ()
  }) : (tensor<4xf32>, tensor<4xf32>) -> tensor<4xf32>
  %1 = "linalg.generic"(%0, %b) <{indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: f32, %out: f32):
    "linalg.yield"(%in) : (f32) -> ()
  }) : (tensor<4xf32>, tensor<4xf32>) -> tensor<4xf32>
  "func.return"(%1) : (tensor<4xf32>) -> ()
}) : () -> ()

// The body yields the block argument of the init: the result is replaced by
// the init (`eraseIdentityGenericInit`).
// CHECK-LABEL: func.func @yield_init
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<4x8xi32>, %[[B:[^:]+]]: tensor<4x8xi32>)
// CHECK:         "func.return"(%[[B]])
"func.func"() <{function_type = (tensor<4x8xi32>, tensor<4x8xi32>) -> tensor<4x8xi32>, sym_name = "yield_init"}> ({
^bb0(%a: tensor<4x8xi32>, %b: tensor<4x8xi32>):
  %0 = "linalg.generic"(%a, %b) <{indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%out) : (i32) -> ()
  }) : (tensor<4x8xi32>, tensor<4x8xi32>) -> tensor<4x8xi32>
  "func.return"(%0) : (tensor<4x8xi32>) -> ()
}) : () -> ()

// Negative: a transpose has different maps for its input and its init.
// CHECK-LABEL: func.func @different_maps
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (tensor<4x4xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>, sym_name = "different_maps"}> ({
^bb0(%a: tensor<4x4xi32>, %b: tensor<4x4xi32>):
  %0 = "linalg.generic"(%a, %b) <{indexing_maps = [affine_map<(d0, d1) -> (d1, d0)>, affine_map<(d0, d1) -> (d0, d1)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%in) : (i32) -> ()
  }) : (tensor<4x4xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>
  "func.return"(%0) : (tensor<4x4xi32>) -> ()
}) : () -> ()

// Negative: equal maps that are not permutations. This generic only copies the
// first column of its input, and keeps the second column of its init.
// CHECK-LABEL: func.func @equal_maps_with_constant
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (tensor<4x2xi32>, tensor<4x2xi32>) -> tensor<4x2xi32>, sym_name = "equal_maps_with_constant"}> ({
^bb0(%a: tensor<4x2xi32>, %b: tensor<4x2xi32>):
  %0 = "linalg.generic"(%a, %b) <{indexing_maps = [affine_map<(d0) -> (d0, 0)>, affine_map<(d0) -> (d0, 0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%in) : (i32) -> ()
  }) : (tensor<4x2xi32>, tensor<4x2xi32>) -> tensor<4x2xi32>
  "func.return"(%0) : (tensor<4x2xi32>) -> ()
}) : () -> ()

// Negative: this generic only copies the diagonal of its input.
// CHECK-LABEL: func.func @equal_maps_with_repeated_dim
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (tensor<4x4xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>, sym_name = "equal_maps_with_repeated_dim"}> ({
^bb0(%a: tensor<4x4xi32>, %b: tensor<4x4xi32>):
  %0 = "linalg.generic"(%a, %b) <{indexing_maps = [affine_map<(d0) -> (d0, d0)>, affine_map<(d0) -> (d0, d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%in) : (i32) -> ()
  }) : (tensor<4x4xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>
  "func.return"(%0) : (tensor<4x4xi32>) -> ()
}) : () -> ()

// Negative: the input and the result have different types. Upstream inserts a
// `tensor.cast`, which VeIR does not have. The types can only differ with a
// dimension of size 0, which the verifier does not check.
// CHECK-LABEL: func.func @mismatched_types
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (tensor<1x2x3xi32>) -> tensor<0x2x3xi32>, sym_name = "mismatched_types"}> ({
^bb0(%a: tensor<1x2x3xi32>):
  %init = "tensor.empty"() : () -> tensor<0x2x3xi32>
  %0 = "linalg.generic"(%a, %init) <{indexing_maps = [affine_map<(d0, d1, d2) -> (d0, d1, d2)>, affine_map<(d0, d1, d2) -> (d0, d1, d2)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%in) : (i32) -> ()
  }) : (tensor<1x2x3xi32>, tensor<0x2x3xi32>) -> tensor<0x2x3xi32>
  "func.return"(%0) : (tensor<0x2x3xi32>) -> ()
}) : () -> ()

// Negative: a scalar input cannot replace a rank-0 tensor result.
// CHECK-LABEL: func.func @scalar_input
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (i32) -> tensor<i32>, sym_name = "scalar_input"}> ({
^bb0(%a: i32):
  %init = "tensor.empty"() : () -> tensor<i32>
  %0 = "linalg.generic"(%a, %init) <{indexing_maps = [affine_map<() -> ()>, affine_map<() -> ()>], iterator_types = [], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%in) : (i32) -> ()
  }) : (i32, tensor<i32>) -> tensor<i32>
  "func.return"(%0) : (tensor<i32>) -> ()
}) : () -> ()

// Negative: the body must only hold the `linalg.yield`. A dead `arith` op in
// the body would be erased by the greedy driver first, so this uses an op that
// is not trivially dead.
// CHECK-LABEL: func.func @body_with_extra_op
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "test.test"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (tensor<4x8xi32>, tensor<4x8xi32>) -> tensor<4x8xi32>, sym_name = "body_with_extra_op"}> ({
^bb0(%a: tensor<4x8xi32>, %b: tensor<4x8xi32>):
  %0 = "linalg.generic"(%a, %b) <{indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "test.test"(%in) : (i32) -> ()
    "linalg.yield"(%in) : (i32) -> ()
  }) : (tensor<4x8xi32>, tensor<4x8xi32>) -> tensor<4x8xi32>
  "func.return"(%0) : (tensor<4x8xi32>) -> ()
}) : () -> ()

// Negative: the yielded value is defined outside of the generic.
// CHECK-LABEL: func.func @yield_outside_value
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (tensor<4x16xi32>, i32) -> tensor<4x16xi32>, sym_name = "yield_outside_value"}> ({
^bb0(%a: tensor<4x16xi32>, %c: i32):
  %0 = "linalg.generic"(%a, %a) <{indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%c) : (i32) -> ()
  }) : (tensor<4x16xi32>, tensor<4x16xi32>) -> tensor<4x16xi32>
  "func.return"(%0) : (tensor<4x16xi32>) -> ()
}) : () -> ()

// Yielding the init with an empty init, and a permutation.
// CHECK-LABEL: func.func @yield_init_permutation
// CHECK:         %[[E:.*]] = "tensor.empty"
// CHECK:         "func.return"(%[[E]])
"func.func"() <{function_type = (tensor<3x5xi32>) -> tensor<3x5xi32>, sym_name = "yield_init_permutation"}> ({
^bb0(%a: tensor<3x5xi32>):
  %init = "tensor.empty"() : () -> tensor<3x5xi32>
  %0 = "linalg.generic"(%a, %init) <{indexing_maps = [affine_map<(d0, d1) -> (d1, d0)>, affine_map<(d0, d1) -> (d1, d0)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%out) : (i32) -> ()
  }) : (tensor<3x5xi32>, tensor<3x5xi32>) -> tensor<3x5xi32>
  "func.return"(%0) : (tensor<3x5xi32>) -> ()
}) : () -> ()

// Negative: yielding the init with different maps for the input and the init.
// CHECK-LABEL: func.func @yield_init_different_maps
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (tensor<4x4xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>, sym_name = "yield_init_different_maps"}> ({
^bb0(%a: tensor<4x4xi32>, %b: tensor<4x4xi32>):
  %0 = "linalg.generic"(%a, %b) <{indexing_maps = [affine_map<(d0, d1) -> (d1, d0)>, affine_map<(d0, d1) -> (d0, d1)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%out) : (i32) -> ()
  }) : (tensor<4x4xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>
  "func.return"(%0) : (tensor<4x4xi32>) -> ()
}) : () -> ()

// Negative: yielding the init when the input has another type. Upstream
// forwards the init anyway; this pattern requires all operand types to agree.
// CHECK-LABEL: func.func @yield_init_mismatched_input
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (tensor<1x2xi32>, tensor<0x2xi32>) -> tensor<0x2xi32>, sym_name = "yield_init_mismatched_input"}> ({
^bb0(%a: tensor<1x2xi32>, %b: tensor<0x2xi32>):
  %0 = "linalg.generic"(%a, %b) <{indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 1>}> ({
  ^bb0(%in: i32, %out: i32):
    "linalg.yield"(%out) : (i32) -> ()
  }) : (tensor<1x2xi32>, tensor<0x2xi32>) -> tensor<0x2xi32>
  "func.return"(%0) : (tensor<0x2xi32>) -> ()
}) : () -> ()

// Several operands (`eraseIdentityGenericN`), all of the same type: two
// inputs, the body yields the first one.
// CHECK-LABEL: func.func @two_inputs_first
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<4xi32>, %[[B:[^:]+]]: tensor<4xi32>, %[[C:[^:]+]]: tensor<4xi32>)
// CHECK:         "func.return"(%[[A]])
"func.func"() <{function_type = (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> tensor<4xi32>, sym_name = "two_inputs_first"}> ({
^bb0(%a0: tensor<4xi32>, %a1: tensor<4xi32>, %a2: tensor<4xi32>):
  %0 = "linalg.generic"(%a0, %a1, %a2) <{indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 2, 1>}> ({
  ^bb0(%x0: i32, %x1: i32, %x2: i32):
    "linalg.yield"(%x0) : (i32) -> ()
  }) : (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> tensor<4xi32>
  "func.return"(%0) : (tensor<4xi32>) -> ()
}) : () -> ()

// Two inputs, the body yields the second one.
// CHECK-LABEL: func.func @two_inputs_second
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<4xi32>, %[[B:[^:]+]]: tensor<4xi32>, %[[C:[^:]+]]: tensor<4xi32>)
// CHECK:         "func.return"(%[[B]])
"func.func"() <{function_type = (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> tensor<4xi32>, sym_name = "two_inputs_second"}> ({
^bb0(%a0: tensor<4xi32>, %a1: tensor<4xi32>, %a2: tensor<4xi32>):
  %0 = "linalg.generic"(%a0, %a1, %a2) <{indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 2, 1>}> ({
  ^bb0(%x0: i32, %x1: i32, %x2: i32):
    "linalg.yield"(%x1) : (i32) -> ()
  }) : (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> tensor<4xi32>
  "func.return"(%0) : (tensor<4xi32>) -> ()
}) : () -> ()

// One input and two inits, the body yields the inits swapped.
// CHECK-LABEL: func.func @two_inits_swapped
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<4xi32>, %[[B:[^:]+]]: tensor<4xi32>, %[[C:[^:]+]]: tensor<4xi32>)
// CHECK:         "func.return"(%[[C]], %[[B]])
"func.func"() <{function_type = (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> (tensor<4xi32>, tensor<4xi32>), sym_name = "two_inits_swapped"}> ({
^bb0(%a0: tensor<4xi32>, %a1: tensor<4xi32>, %a2: tensor<4xi32>):
  %0:2 = "linalg.generic"(%a0, %a1, %a2) <{indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 2>}> ({
  ^bb0(%x0: i32, %x1: i32, %x2: i32):
    "linalg.yield"(%x2, %x1) : (i32, i32) -> ()
  }) : (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> (tensor<4xi32>, tensor<4xi32>)
  "func.return"(%0#0, %0#1) : (tensor<4xi32>, tensor<4xi32>) -> ()
}) : () -> ()

// One input and two inits, the body yields the input twice.
// CHECK-LABEL: func.func @two_inits_input_twice
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<4xi32>, %[[B:[^:]+]]: tensor<4xi32>, %[[C:[^:]+]]: tensor<4xi32>)
// CHECK:         "func.return"(%[[A]], %[[A]])
"func.func"() <{function_type = (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> (tensor<4xi32>, tensor<4xi32>), sym_name = "two_inits_input_twice"}> ({
^bb0(%a0: tensor<4xi32>, %a1: tensor<4xi32>, %a2: tensor<4xi32>):
  %0:2 = "linalg.generic"(%a0, %a1, %a2) <{indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 2>}> ({
  ^bb0(%x0: i32, %x1: i32, %x2: i32):
    "linalg.yield"(%x0, %x0) : (i32, i32) -> ()
  }) : (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> (tensor<4xi32>, tensor<4xi32>)
  "func.return"(%0#0, %0#1) : (tensor<4xi32>, tensor<4xi32>) -> ()
}) : () -> ()

// One input and two inits, the body yields the inits.
// CHECK-LABEL: func.func @two_inits_kept
// CHECK-SAME:    (%[[A:[^:]+]]: tensor<4xi32>, %[[B:[^:]+]]: tensor<4xi32>, %[[C:[^:]+]]: tensor<4xi32>)
// CHECK:         "func.return"(%[[B]], %[[C]])
"func.func"() <{function_type = (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> (tensor<4xi32>, tensor<4xi32>), sym_name = "two_inits_kept"}> ({
^bb0(%a0: tensor<4xi32>, %a1: tensor<4xi32>, %a2: tensor<4xi32>):
  %0:2 = "linalg.generic"(%a0, %a1, %a2) <{indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 2>}> ({
  ^bb0(%x0: i32, %x1: i32, %x2: i32):
    "linalg.yield"(%x1, %x2) : (i32, i32) -> ()
  }) : (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> (tensor<4xi32>, tensor<4xi32>)
  "func.return"(%0#0, %0#1) : (tensor<4xi32>, tensor<4xi32>) -> ()
}) : () -> ()

// Negative: one input and two inits yielding (input, init 0). This is valid,
// but not one of the instantiated arities of `eraseIdentityGenericN`.
// CHECK-LABEL: func.func @two_inits_not_instantiated
// CHECK:         %[[G:.*]]:2 = "linalg.generic"
// CHECK:         "func.return"(%[[G]]#0, %[[G]]#1)
"func.func"() <{function_type = (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> (tensor<4xi32>, tensor<4xi32>), sym_name = "two_inits_not_instantiated"}> ({
^bb0(%a0: tensor<4xi32>, %a1: tensor<4xi32>, %a2: tensor<4xi32>):
  %0:2 = "linalg.generic"(%a0, %a1, %a2) <{indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 2>}> ({
  ^bb0(%x0: i32, %x1: i32, %x2: i32):
    "linalg.yield"(%x0, %x1) : (i32, i32) -> ()
  }) : (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> (tensor<4xi32>, tensor<4xi32>)
  "func.return"(%0#0, %0#1) : (tensor<4xi32>, tensor<4xi32>) -> ()
}) : () -> ()

// Negative: three inputs, an arity that is not instantiated.
// CHECK-LABEL: func.func @three_inputs
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> tensor<4xi32>, sym_name = "three_inputs"}> ({
^bb0(%a0: tensor<4xi32>, %a1: tensor<4xi32>, %a2: tensor<4xi32>, %a3: tensor<4xi32>):
  %0 = "linalg.generic"(%a0, %a1, %a2, %a3) <{indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>], iterator_types = [#linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 3, 1>}> ({
  ^bb0(%x0: i32, %x1: i32, %x2: i32, %x3: i32):
    "linalg.yield"(%x2) : (i32) -> ()
  }) : (tensor<4xi32>, tensor<4xi32>, tensor<4xi32>, tensor<4xi32>) -> tensor<4xi32>
  "func.return"(%0) : (tensor<4xi32>) -> ()
}) : () -> ()

// Negative: two inputs whose maps differ.
// CHECK-LABEL: func.func @two_inputs_different_maps
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (tensor<4x4xi32>, tensor<4x4xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>, sym_name = "two_inputs_different_maps"}> ({
^bb0(%a0: tensor<4x4xi32>, %a1: tensor<4x4xi32>, %a2: tensor<4x4xi32>):
  %0 = "linalg.generic"(%a0, %a1, %a2) <{indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d1, d0)>, affine_map<(d0, d1) -> (d0, d1)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 2, 1>}> ({
  ^bb0(%x0: i32, %x1: i32, %x2: i32):
    "linalg.yield"(%x1) : (i32) -> ()
  }) : (tensor<4x4xi32>, tensor<4x4xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>
  "func.return"(%0) : (tensor<4x4xi32>) -> ()
}) : () -> ()

// Negative: two inputs of different types. Upstream forwards the second input,
// which has the result type; this pattern requires all operand types to agree.
// CHECK-LABEL: func.func @two_inputs_different_types
// CHECK:         %[[G:.*]] = "linalg.generic"
// CHECK:         "func.return"(%[[G]])
"func.func"() <{function_type = (tensor<1x2xi32>, tensor<0x2xi32>, tensor<0x2xi32>) -> tensor<0x2xi32>, sym_name = "two_inputs_different_types"}> ({
^bb0(%a0: tensor<1x2xi32>, %a1: tensor<0x2xi32>, %a2: tensor<0x2xi32>):
  %0 = "linalg.generic"(%a0, %a1, %a2) <{indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 2, 1>}> ({
  ^bb0(%x0: i32, %x1: i32, %x2: i32):
    "linalg.yield"(%x1) : (i32) -> ()
  }) : (tensor<1x2xi32>, tensor<0x2xi32>, tensor<0x2xi32>) -> tensor<0x2xi32>
  "func.return"(%0) : (tensor<0x2xi32>) -> ()
}) : () -> ()

// Negative: swapped inits of different types, where result `j` does not have
// the type of the forwarded init.
// CHECK-LABEL: func.func @two_inits_mismatched
// CHECK:         %[[G:.*]]:2 = "linalg.generic"
// CHECK:         "func.return"(%[[G]]#0, %[[G]]#1)
"func.func"() <{function_type = (tensor<1x2xi32>, tensor<1x2xi32>, tensor<0x2xi32>) -> (tensor<1x2xi32>, tensor<0x2xi32>), sym_name = "two_inits_mismatched"}> ({
^bb0(%a0: tensor<1x2xi32>, %a1: tensor<1x2xi32>, %a2: tensor<0x2xi32>):
  %0:2 = "linalg.generic"(%a0, %a1, %a2) <{indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>], iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>], operandSegmentSizes = array<i32: 1, 2>}> ({
  ^bb0(%x0: i32, %x1: i32, %x2: i32):
    "linalg.yield"(%x2, %x1) : (i32, i32) -> ()
  }) : (tensor<1x2xi32>, tensor<1x2xi32>, tensor<0x2xi32>) -> (tensor<1x2xi32>, tensor<0x2xi32>)
  "func.return"(%0#0, %0#1) : (tensor<1x2xi32>, tensor<0x2xi32>) -> ()
}) : () -> ()

}) : () -> ()
