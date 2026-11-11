// RUN: veir-opt %s -p=linalg-puddle | filecheck %s
// RUN: veir-opt %s -p=linalg-puddle --print-op-generic | veir-opt > /dev/null

// A `linalg.unpack` does not read its destination: a destination produced by a
// `linalg.unpack` or a `linalg.pack` is replaced by the destination of that operation
// (upstream's `unpack(destinationStyleOp(x)) -> unpack(x)`).

"builtin.module"() ({
// CHECK-LABEL: func.func @unpack_into_unpack
// CHECK-SAME:    (%[[X:.*]]: tensor<3x2xi32>, %[[Y:.*]]: tensor<3x2xi32>, %[[D:.*]]: tensor<5xi32>)
// CHECK:         %[[U:.*]] = "linalg.unpack"(%[[X]], %[[D]])
// CHECK-SAME:      "inner_dims_pos" = array<i64: 0>
// CHECK-SAME:      "static_inner_tiles" = array<i64: 2>
// CHECK:         "func.return"(%[[U]])
"func.func"() <{function_type = (tensor<3x2xi32>, tensor<3x2xi32>, tensor<5xi32>) -> tensor<5xi32>, sym_name = "unpack_into_unpack"}> ({
^bb0(%x: tensor<3x2xi32>, %y: tensor<3x2xi32>, %d: tensor<5xi32>):
  %i = "linalg.unpack"(%y, %d) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<3x2xi32>, tensor<5xi32>) -> tensor<5xi32>
  %u = "linalg.unpack"(%x, %i) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<3x2xi32>, tensor<5xi32>) -> tensor<5xi32>
  "func.return"(%u) : (tensor<5xi32>) -> ()
}) : () -> ()

// The inner unpack may have another layout, and the chain is bypassed entirely.
// CHECK-LABEL: func.func @unpack_into_unpack_chain
// CHECK-SAME:    (%[[X:.*]]: tensor<2x4x2xi32>, %[[Y:.*]]: tensor<4x2x2xi32>, %[[D:.*]]: tensor<4x4xi32>)
// CHECK:         %[[U:.*]] = "linalg.unpack"(%[[X]], %[[D]])
// CHECK-SAME:      "inner_dims_pos" = array<i64: 0>
// CHECK:         "func.return"(%[[U]])
"func.func"() <{function_type = (tensor<2x4x2xi32>, tensor<4x2x2xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>, sym_name = "unpack_into_unpack_chain"}> ({
^bb0(%x: tensor<2x4x2xi32>, %y: tensor<4x2x2xi32>, %d: tensor<4x4xi32>):
  %i = "linalg.unpack"(%y, %d) <{inner_dims_pos = array<i64: 1>, static_inner_tiles = array<i64: 2>}> : (tensor<4x2x2xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>
  %j = "linalg.unpack"(%y, %i) <{inner_dims_pos = array<i64: 1>, static_inner_tiles = array<i64: 2>}> : (tensor<4x2x2xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>
  %u = "linalg.unpack"(%x, %j) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<2x4x2xi32>, tensor<4x4xi32>) -> tensor<4x4xi32>
  "func.return"(%u) : (tensor<4x4xi32>) -> ()
}) : () -> ()

// CHECK-LABEL: func.func @unpack_into_pack
// CHECK-SAME:    (%[[X:.*]]: tensor<2x2x2xi32>, %[[Y:.*]]: tensor<8xi32>, %[[D:.*]]: tensor<4x2xi32>)
// CHECK:         %[[U:.*]] = "linalg.unpack"(%[[X]], %[[D]])
// CHECK:         "func.return"(%[[U]])
"func.func"() <{function_type = (tensor<2x2x2xi32>, tensor<8xi32>, tensor<4x2xi32>) -> tensor<4x2xi32>, sym_name = "unpack_into_pack"}> ({
^bb0(%x: tensor<2x2x2xi32>, %y: tensor<8xi32>, %d: tensor<4x2xi32>):
  %i = "linalg.pack"(%y, %d) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<8xi32>, tensor<4x2xi32>) -> tensor<4x2xi32>
  %u = "linalg.unpack"(%x, %i) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<2x2x2xi32>, tensor<4x2xi32>) -> tensor<4x2xi32>
  "func.return"(%u) : (tensor<4x2xi32>) -> ()
}) : () -> ()

// The source of an unpack is read: it is not bypassed.
// CHECK-LABEL: func.func @unpack_of_unpack_source
// CHECK:         %[[I:.*]] = "linalg.unpack"
// CHECK:         %[[U:.*]] = "linalg.unpack"(%[[I]],
// CHECK:         "func.return"(%[[U]])
"func.func"() <{function_type = (tensor<2x2x2xi32>, tensor<4x2xi32>, tensor<8xi32>) -> tensor<8xi32>, sym_name = "unpack_of_unpack_source"}> ({
^bb0(%x: tensor<2x2x2xi32>, %d: tensor<4x2xi32>, %e: tensor<8xi32>):
  %i = "linalg.unpack"(%x, %d) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<2x2x2xi32>, tensor<4x2xi32>) -> tensor<4x2xi32>
  %u = "linalg.unpack"(%i, %e) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<4x2xi32>, tensor<8xi32>) -> tensor<8xi32>
  "func.return"(%u) : (tensor<8xi32>) -> ()
}) : () -> ()

}) : () -> ()
