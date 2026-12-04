// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: %if mlir-min-23 %{ MLIR_INVALID %}

// There is one tile per tiled dimension of `linalg.pack`.
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<4x6xi32>, tensor<2x6x2x2xi32>, i32, i64, index) -> (), sym_name = "main"}> ({
  ^bb0(%u: tensor<4x6xi32>, %p: tensor<2x6x2x2xi32>, %c: i32, %f: i64, %i: index):
    %0 = "linalg.pack"(%u, %p) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 2, 2>}> : (tensor<4x6xi32>, tensor<2x6x2x2xi32>) -> tensor<2x6x2x2xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: linalg.pack: tiling factors must equal the number of dimensions to tile
