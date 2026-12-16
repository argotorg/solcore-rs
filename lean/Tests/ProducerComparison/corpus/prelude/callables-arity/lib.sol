pragma solcore;

export { Binary, Unary };

type Binary = function (word, word) returns (word);
type Unary = function (word) returns (word);
