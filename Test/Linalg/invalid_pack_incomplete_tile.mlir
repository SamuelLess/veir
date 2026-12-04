// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: %if mlir-min-23 %{ MLIR_INVALID %}

// Without a padding value, the tiles of `linalg.pack` divide the dimensions they tile.
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<5x6xi32>, tensor<3x6x2xi32>, i32, i64, index) -> (), sym_name = "main"}> ({
  ^bb0(%u: tensor<5x6xi32>, %p: tensor<3x6x2xi32>, %c: i32, %f: i64, %i: index):
    %0 = "linalg.pack"(%u, %p) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<5x6xi32>, tensor<3x6x2xi32>) -> tensor<3x6x2xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: linalg.pack: invalid tile factor or output size provided. Only full tiles are supported when padding_value is not set
