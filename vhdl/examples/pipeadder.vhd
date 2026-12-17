library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity pipeadder is
  port (clk : in std_logic;
        a, b : in unsigned(15 downto 0);
        y : out unsigned(15 downto 0));
end entity;
architecture rtl of pipeadder is
begin
  process(clk)
  begin
    if rising_edge(clk) then
      y <= (a + b);
    end if;
  end process;
end architecture;
