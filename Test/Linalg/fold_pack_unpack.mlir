// RUN: veir-opt %s -p=linalg-puddle | filecheck %s
// RUN: veir-opt %s -p=linalg-puddle --print-op-generic | veir-opt > /dev/null

// The round-trip folds of `linalg.pack` and `linalg.unpack`, as upstream MLIR's
// `UnPackOp::canonicalize` and `PackOp::canonicalize`: `unpack(pack(x))` and
// `pack(unpack(x))` are replaced by `x` when the two operations have the same
// `inner_dims_pos`, tiles and `outer_dims_perm`, the pack has no padding value,
// and `x` has the type of the destination of the outer operation. The inner
// operation is left in place, without uses.

"builtin.module"() ({

// CHECK-LABEL: func.func @unpack_of_pack
// CHECK-SAME:    (%[[X:[^:]+]]: tensor<4x6xi32>
// CHECK-NOT:     "linalg.unpack"
// CHECK:         "func.return"(%[[X]])
"func.func"() <{function_type = (tensor<4x6xi32>, tensor<2x3x2x2xi32>) -> tensor<4x6xi32>, sym_name = "unpack_of_pack"}> ({
^bb0(%x: tensor<4x6xi32>, %d: tensor<2x3x2x2xi32>):
  %p = "linalg.pack"(%x, %d) <{inner_dims_pos = array<i64: 0, 1>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 2, 2>}> : (tensor<4x6xi32>, tensor<2x3x2x2xi32>) -> tensor<2x3x2x2xi32>
  %u = "linalg.unpack"(%p, %x) <{inner_dims_pos = array<i64: 0, 1>, static_inner_tiles = array<i64: 2, 2>}> : (tensor<2x3x2x2xi32>, tensor<4x6xi32>) -> tensor<4x6xi32>
  "func.return"(%u) : (tensor<4x6xi32>) -> ()
}) : () -> ()

// The destination of the unpack can be any tensor of the type of `x`.
// CHECK-LABEL: func.func @unpack_of_pack_other_dest
// CHECK-SAME:    (%[[X:[^:]+]]: tensor<4x6xi32>
// CHECK-NOT:     "linalg.unpack"
// CHECK:         "func.return"(%[[X]])
"func.func"() <{function_type = (tensor<4x6xi32>, tensor<6x2x2xi32>, tensor<4x6xi32>) -> tensor<4x6xi32>, sym_name = "unpack_of_pack_other_dest"}> ({
^bb0(%x: tensor<4x6xi32>, %d: tensor<6x2x2xi32>, %e: tensor<4x6xi32>):
  %p = "linalg.pack"(%x, %d) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, outer_dims_perm = array<i64: 1, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<4x6xi32>, tensor<6x2x2xi32>) -> tensor<6x2x2xi32>
  %u = "linalg.unpack"(%p, %e) <{inner_dims_pos = array<i64: 0>, outer_dims_perm = array<i64: 1, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<6x2x2xi32>, tensor<4x6xi32>) -> tensor<4x6xi32>
  "func.return"(%u) : (tensor<4x6xi32>) -> ()
}) : () -> ()

// An absent `outer_dims_perm` is the identity permutation.
// CHECK-LABEL: func.func @unpack_of_pack_identity_perm
// CHECK-SAME:    (%[[X:[^:]+]]: tensor<4x6xi32>
// CHECK-NOT:     "linalg.unpack"
// CHECK:         "func.return"(%[[X]])
"func.func"() <{function_type = (tensor<4x6xi32>, tensor<2x6x2xi32>) -> tensor<4x6xi32>, sym_name = "unpack_of_pack_identity_perm"}> ({
^bb0(%x: tensor<4x6xi32>, %d: tensor<2x6x2xi32>):
  %p = "linalg.pack"(%x, %d) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, outer_dims_perm = array<i64: 0, 1>, static_inner_tiles = array<i64: 2>}> : (tensor<4x6xi32>, tensor<2x6x2xi32>) -> tensor<2x6x2xi32>
  %u = "linalg.unpack"(%p, %x) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<2x6x2xi32>, tensor<4x6xi32>) -> tensor<4x6xi32>
  "func.return"(%u) : (tensor<4x6xi32>) -> ()
}) : () -> ()

// The unpack drops the padding of the pack. Upstream does not fold this case.
// CHECK-LABEL: func.func @unpack_of_padded_pack
// CHECK-SAME:    (%[[X:[^:]+]]: tensor<5x6xi32>
// CHECK-NOT:     "linalg.unpack"
// CHECK:         "func.return"(%[[X]])
"func.func"() <{function_type = (tensor<5x6xi32>, tensor<3x6x2xi32>, i32) -> tensor<5x6xi32>, sym_name = "unpack_of_padded_pack"}> ({
^bb0(%x: tensor<5x6xi32>, %d: tensor<3x6x2xi32>, %pad: i32):
  %p = "linalg.pack"(%x, %d, %pad) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 1, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<5x6xi32>, tensor<3x6x2xi32>, i32) -> tensor<3x6x2xi32>
  %u = "linalg.unpack"(%p, %x) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<3x6x2xi32>, tensor<5x6xi32>) -> tensor<5x6xi32>
  "func.return"(%u) : (tensor<5x6xi32>) -> ()
}) : () -> ()

// The unpack is to a smaller tensor than the source of the pack: both 5 and 6 rows
// are packed into 3 tiles of 2. The result is not `x`.
// CHECK-LABEL: func.func @unpack_of_pack_smaller_dest
// CHECK:         %[[U:.*]] = "linalg.unpack"
// CHECK:         "func.return"(%[[U]])
"func.func"() <{function_type = (tensor<6x6xi32>, tensor<3x6x2xi32>, tensor<5x6xi32>) -> tensor<5x6xi32>, sym_name = "unpack_of_pack_smaller_dest"}> ({
^bb0(%x: tensor<6x6xi32>, %d: tensor<3x6x2xi32>, %e: tensor<5x6xi32>):
  %p = "linalg.pack"(%x, %d) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<6x6xi32>, tensor<3x6x2xi32>) -> tensor<3x6x2xi32>
  %u = "linalg.unpack"(%p, %e) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<3x6x2xi32>, tensor<5x6xi32>) -> tensor<5x6xi32>
  "func.return"(%u) : (tensor<5x6xi32>) -> ()
}) : () -> ()

// The two operations tile different dimensions: the unpack transposes the tiles.
// CHECK-LABEL: func.func @unpack_of_pack_other_inner_dims_pos
// CHECK:         %[[U:.*]] = "linalg.unpack"
// CHECK:         "func.return"(%[[U]])
"func.func"() <{function_type = (tensor<4x4xi32>, tensor<2x2x2x2xi32>) -> tensor<4x4xi32>, sym_name = "unpack_of_pack_other_inner_dims_pos"}> ({
^bb0(%x: tensor<4x4xi32>, %d: tensor<2x2x2x2xi32>):
  %p = "linalg.pack"(%x, %d) <{inner_dims_pos = array<i64: 0, 1>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 2, 2>}> : (tensor<4x4xi32>, tensor<2x2x2x2xi32>) -> tensor<2x2x2x2xi32>
  %u = "linalg.unpack"(%p, %x) <{inner_dims_pos = array<i64: 1, 0>, static_inner_tiles = array<i64: 2, 2>}> : (tensor<2x2x2x2xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>
  "func.return"(%u) : (tensor<4x4xi32>) -> ()
}) : () -> ()

// The outer permutations differ.
// CHECK-LABEL: func.func @unpack_of_pack_other_outer_dims_perm
// CHECK:         %[[U:.*]] = "linalg.unpack"
// CHECK:         "func.return"(%[[U]])
"func.func"() <{function_type = (tensor<4x2xi32>, tensor<2x2x2xi32>) -> tensor<4x2xi32>, sym_name = "unpack_of_pack_other_outer_dims_perm"}> ({
^bb0(%x: tensor<4x2xi32>, %d: tensor<2x2x2xi32>):
  %p = "linalg.pack"(%x, %d) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<4x2xi32>, tensor<2x2x2xi32>) -> tensor<2x2x2xi32>
  %u = "linalg.unpack"(%p, %x) <{inner_dims_pos = array<i64: 0>, outer_dims_perm = array<i64: 1, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<2x2x2xi32>, tensor<4x2xi32>) -> tensor<4x2xi32>
  "func.return"(%u) : (tensor<4x2xi32>) -> ()
}) : () -> ()

// CHECK-LABEL: func.func @pack_of_unpack
// CHECK-SAME:    (%[[X:[^:]+]]: tensor<2x3x2x2xi32>
// CHECK-NOT:     "linalg.pack"
// CHECK:         "func.return"(%[[X]])
"func.func"() <{function_type = (tensor<2x3x2x2xi32>, tensor<4x6xi32>) -> tensor<2x3x2x2xi32>, sym_name = "pack_of_unpack"}> ({
^bb0(%x: tensor<2x3x2x2xi32>, %d: tensor<4x6xi32>):
  %u = "linalg.unpack"(%x, %d) <{inner_dims_pos = array<i64: 0, 1>, static_inner_tiles = array<i64: 2, 2>}> : (tensor<2x3x2x2xi32>, tensor<4x6xi32>) -> tensor<4x6xi32>
  %p = "linalg.pack"(%u, %x) <{inner_dims_pos = array<i64: 0, 1>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 2, 2>}> : (tensor<4x6xi32>, tensor<2x3x2x2xi32>) -> tensor<2x3x2x2xi32>
  "func.return"(%p) : (tensor<2x3x2x2xi32>) -> ()
}) : () -> ()

// CHECK-LABEL: func.func @pack_of_unpack_perm
// CHECK-SAME:    (%[[X:[^:]+]]: tensor<3x2x2xi32>
// CHECK-NOT:     "linalg.pack"
// CHECK:         "func.return"(%[[X]])
"func.func"() <{function_type = (tensor<3x2x2xi32>, tensor<4x3xi32>, tensor<3x2x2xi32>) -> tensor<3x2x2xi32>, sym_name = "pack_of_unpack_perm"}> ({
^bb0(%x: tensor<3x2x2xi32>, %d: tensor<4x3xi32>, %e: tensor<3x2x2xi32>):
  %u = "linalg.unpack"(%x, %d) <{inner_dims_pos = array<i64: 0>, outer_dims_perm = array<i64: 1, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<3x2x2xi32>, tensor<4x3xi32>) -> tensor<4x3xi32>
  %p = "linalg.pack"(%u, %e) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, outer_dims_perm = array<i64: 1, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<4x3xi32>, tensor<3x2x2xi32>) -> tensor<3x2x2xi32>
  "func.return"(%p) : (tensor<3x2x2xi32>) -> ()
}) : () -> ()

// The unpack drops the last row of `x`, which the pack fills with the padding
// value: the result is not `x`.
// CHECK-LABEL: func.func @pack_of_unpack_padded
// CHECK:         %[[P:.*]] = "linalg.pack"
// CHECK:         "func.return"(%[[P]])
"func.func"() <{function_type = (tensor<3x6x2xi32>, tensor<5x6xi32>, i32) -> tensor<3x6x2xi32>, sym_name = "pack_of_unpack_padded"}> ({
^bb0(%x: tensor<3x6x2xi32>, %d: tensor<5x6xi32>, %pad: i32):
  %u = "linalg.unpack"(%x, %d) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<3x6x2xi32>, tensor<5x6xi32>) -> tensor<5x6xi32>
  %p = "linalg.pack"(%u, %x, %pad) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 1, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<5x6xi32>, tensor<3x6x2xi32>, i32) -> tensor<3x6x2xi32>
  "func.return"(%p) : (tensor<3x6x2xi32>) -> ()
}) : () -> ()

// A padding value that is not needed also blocks the fold, as upstream (which
// first drops such a padding value, a rewrite that VeIR does not have).
// CHECK-LABEL: func.func @pack_of_unpack_unused_padding
// CHECK:         %[[P:.*]] = "linalg.pack"
// CHECK:         "func.return"(%[[P]])
"func.func"() <{function_type = (tensor<3x6x2xi32>, tensor<6x6xi32>, i32) -> tensor<3x6x2xi32>, sym_name = "pack_of_unpack_unused_padding"}> ({
^bb0(%x: tensor<3x6x2xi32>, %d: tensor<6x6xi32>, %pad: i32):
  %u = "linalg.unpack"(%x, %d) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<3x6x2xi32>, tensor<6x6xi32>) -> tensor<6x6xi32>
  %p = "linalg.pack"(%u, %x, %pad) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 1, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<6x6xi32>, tensor<3x6x2xi32>, i32) -> tensor<3x6x2xi32>
  "func.return"(%p) : (tensor<3x6x2xi32>) -> ()
}) : () -> ()

// The two operations tile different dimensions.
// CHECK-LABEL: func.func @pack_of_unpack_other_inner_dims_pos
// CHECK:         %[[P:.*]] = "linalg.pack"
// CHECK:         "func.return"(%[[P]])
"func.func"() <{function_type = (tensor<2x2x2x2xi32>, tensor<4x4xi32>) -> tensor<2x2x2x2xi32>, sym_name = "pack_of_unpack_other_inner_dims_pos"}> ({
^bb0(%x: tensor<2x2x2x2xi32>, %d: tensor<4x4xi32>):
  %u = "linalg.unpack"(%x, %d) <{inner_dims_pos = array<i64: 0, 1>, static_inner_tiles = array<i64: 2, 2>}> : (tensor<2x2x2x2xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>
  %p = "linalg.pack"(%u, %x) <{inner_dims_pos = array<i64: 1, 0>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 2, 2>}> : (tensor<4x4xi32>, tensor<2x2x2x2xi32>) -> tensor<2x2x2x2xi32>
  "func.return"(%p) : (tensor<2x2x2x2xi32>) -> ()
}) : () -> ()

}) : () -> ()
